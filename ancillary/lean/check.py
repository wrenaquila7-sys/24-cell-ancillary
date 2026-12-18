"""Check the six local Lean modules against an existing build of Li's development.

Usage, from ancillary:

    python3 -IBS lean/check.py /path/to/preprints/D4 [/path/to/main.tex]

The steps below run in order, and the first failure ends the check.

1. The declaration names in the paper's Lean passages are all audited. With main.tex beside
   the archive folder or given as an argument, the names are also read from the paper.
2. Li's build: the source inventory, the build location, the compiler, the closure audit
   totals and the six data files in distant/li. Every compiled module of Li's build must have
   the SHA-256 digest recorded in its receipt, and every receipt the digest recorded in
   verified.json, so Li's driver must have finished.
3. File identity: the six modules and audit/Audit.lean have the SHA-256 digests in SOURCES.
4. Source screen, before anything is compiled, since compiling a module runs its commands.
   Only the commands of the deposited modules may occur, and only at the start of a line.
   Every word must be one of the recorded words of the deposited modules, so no other
   command, option, attribute, tactic or name can occur. No strings or name literals are allowed.
   The imports, the declared names and the printed axiom reports must be as recorded.
5. Compilation of each module with auto-bound implicits switched off. Any warning, error or
   unexpected message fails.
6. Audit: audit/Audit.lean reads the compiled files as data without importing them,
   resubmits every constant to the Lean kernel and collects axioms by following terms.
   No code from the six modules runs in this step.
7. Comparison of the audit with the records: the imports of each compiled module, the names
   of all constants in the compiled modules as listed in LOCALS, exactly the three standard
   axioms for every audited name, no other axiom anywhere in the modules, and the SHA-256
   digest of every audited statement in STATEMENTS.
8. The axiom reports printed while compiling, as a consistency check.

Lean runs with an environment of its own that contains only LEAN_PATH, LEAN_SYSROOT and
LEAN_NUM_THREADS.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MANIFEST = "ebbb78cbaa4fe6925aeae34c7490f56508a6762c253d5ef9dfe640cd63554f90"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
PASSLINE = "PASS six Lean modules, kernel replay, axioms and statements"

# SHA-256 of the six modules and of the audit program.
SOURCES = {
    "QPGeneral.lean": "427484b2ab4026aa4b02a00492de8a0af197352b5c20fbe1ec11301645de9853",
    "Pins.lean": "94690d250e1aaf3aa7d3b3aea6fdb50f02ea8cd98cffd1a6b8afda87bf76fe3f",
    "QPNamedA.lean": "dc8ab6041e81d74019e65ab39f78fe2d6c01ecf6241cef8bbb5f8b351173748a",
    "QPNamed.lean": "a35b6fcd86d531b3d99c3b65e8979aec49dd6f231c93e3f19be5f78afa5f6254",
    "QPScalar.lean": "0ef95c7281b9dfa9f42ecbd149da9fb49f83272d6e0a6ae4e9722f749b8c2ee9",
    "Prop21Gate.lean": "54887e51f8590ca135bdcc87ea6e65ab193b1546d0d6d150f2910cfd0a777ca3",
    "audit/Audit.lean": "5367c0a2b6f1b96c681ab6223bbbe47e8195de9e5c12bd034e314db550eee140",
}

# The modules in compilation order, with their imports and the names they declare.
IMPORTS = {
    "QPGeneral": ("CountForms",),
    "Pins": ("CountForms", "PivotSums", "CountFloor", "CountCosts"),
    "QPNamedA": ("QPGeneral", "CountPointwise"),
    "QPNamed": ("QPNamedA", "CountPassII", "CountFourthII", "CountMarkedII"),
    "QPScalar": ("QPNamedA", "CountAll"),
    "Prop21Gate": ("SpherePacking",),
}
DECLARED = {
    "QPGeneral": ("W", "Gstar", "Gstar_nonneg", "pureCostQ", "marksBound", "Q_general",
                  "P_general", "pairSum"),
    "Pins": ("realized_iff", "between_iff", "norm2_eq", "energy_eq", "chebyshev_step",
             "chebyshev_start", "unit_eq", "M_eq", "floor_iff"),
    "QPNamedA": ("secondData", "Hyp", "secondSigns", "secondData_consts", "secondData_prices",
                 "rhs", "rhs_bounds", "rhs_lt", "Q_face", "P_face", "Gstar_face_nonneg",
                 "pairs_as_double", "PY_face", "Y_lower", "W_triple"),
    "QPNamed": ("secondCheck", "Q_named", "Gstar_named_nonneg", "P_named", "P_explicit",
                "Q_explicit", "PY_lower", "W_tables", "W_named_tables"),
    "QPScalar": ("scalarRow",),
    "Prop21Gate": ("prop21_finite", "prop21_distances", "prop21_via_local"),
}
# The #print axioms commands in each module, in order.
PRINTED = {
    "QPGeneral": ("Gstar_nonneg", "pureCostQ", "marksBound", "Q_general", "P_general", "pairSum"),
    "Pins": DECLARED["Pins"],
    "QPNamedA": ("secondSigns", "rhs_bounds", "rhs_lt", "Q_face", "P_face", "Gstar_face_nonneg",
                 "pairs_as_double", "PY_face", "Y_lower", "W_triple"),
    "QPNamed": DECLARED["QPNamed"],
    "QPScalar": ("scalarRow",),
    "Prop21Gate": ("prop21_via_local", "D4.Global.local_count_checked", "prop21_finite",
                   "prop21_distances", "SpherePacking.proposition_2_1"),
}
ORDER = tuple(IMPORTS)
EXTERNAL = ("D4.Global.local_count_checked", "SpherePacking.proposition_2_1")
# Every declaration of the six modules and the two results imported from Li's development.
AUDIT = tuple(name for names in DECLARED.values() for name in names) + EXTERNAL

# Independent inventory of the declarations named in the paper's Lean passages.
# Keep this check available when the archive is unpacked without the paper.
PAPER = {
    "prop21_finite", "prop21_via_local",                                  # Section 2
    "secondData", "rhs", "secondCheck", "Q_named", "P_named",             # Section 3.1
    "W_named_tables", "Hyp",
    "SpherePacking.proposition_2_1", "rhs_bounds", "Gstar_named_nonneg",   # Section 16.2
    "PY_lower", "Y_lower", "scalarRow",
}

# The source screen. Commands may begin only at the start of a line, in these forms.
HEADS = re.compile(r"import \w+|open (scoped )?[\w. ()]+|namespace \w+|end( \w+)?|"
                   r"noncomputable section|variable \{ι : Type\*\} \[DecidableEq ι\]|"
                   r"set_option linter\.unusedSectionVars false|"
                   r"(theorem|def|structure) [^\s:({\[]+( .*)?|#print axioms [\w.]+")
COMMANDS = {"import", "open", "namespace", "end", "section", "noncomputable", "variable",
            "set_option", "theorem", "def", "structure"}
FORBIDDEN = {"sorry", "admit", "sorryAx", "axiom", "opaque", "unsafe", "partial", "extern",
             "implemented_by", "native_decide", "decide", "ofReduceBool", "ofReduceNat",
             "skipKernelTC", "trustCompiler", "run_cmd", "run_elab", "run_meta", "run_tac",
             "elab", "elab_rules", "macro", "macro_rules", "syntax", "notation", "infix",
             "infixl", "infixr", "prefix", "postfix", "initialize", "builtin_initialize",
             "instance", "attribute", "include", "omit", "local", "private", "export",
             "example", "Lean", "IO"}
WORD = re.compile(r"[^\W\d][\w']*")
SYMBOLS = set("\n #'()*+,-./:;<=>?[]^_{|}·‖←→↔∀∃∈∑√∧∪≠≤⊆⊢▸⟨⟩⟪⟫")
# The words of the deposited modules, outside comments.
WORDS = frozenset("""
A Angular B C CertII Check Classical Costs CountAll CountCosts CountFloor CountForms
CountFourthII CountMarkedII CountPassII CountPointwise Credit D D4 Data DecidableEq Disjoint
EdgeII EuclideanSpace F Face Fin Finset Floor Forms Formula Function Global Gstar
Gstar_face_nonneg Gstar_named_nonneg Gstar_nonneg H Hyp I IIPure Iff Incidence Injective K
Kernel K₂ K₃ L LiLeanCheck M M_eq MarkSigns Marked Metric MixedII Nonempty Not P PY_face
PY_lower P_explicit P_face P_general P_named Packing Pairwise PaperStatements Physical PivotSums
Positive PriceII Profile Prop Pure PureII Q QPGeneral QPNamedA Q_explicit Q_face Q_general
Q_named Quartet R Real RealInnerProductSpace Realized Represents Row S Set Short Signs Sparse
SpherePacking Spin SpinII Summable T Tab Triple Tuple Type V W W_named_tables W_tables W_triple
Window4 X Y_lower _ a abs_le abs_real_inner_le_norm absurd actualExcess angular apply at aux
axioms b bank between between_iff by by_contra b₀ b₁ c canonical canonical_mixed cap card card24
card54 card₃ card₄ center change chebyshev_start chebyshev_step classical count countInputs cp
cq cubicCount d def dg diag disj dist div_nonneg e eA eB else end energy energy_eq eq erase
erase_insert exact excess expr e₂ e₃ e₄ f face faceII faceTab faceValid faces_eq false fe feeII
finite_toSet fl floor floor_iff fnn fourth fun g gainII good h h1 h2 h24 hF hI hJ hL hP hT hX
have hd he hi hj hk hm hp hq hs ht hv hx hxy hy hζ hη i if if_pos ij ik image import inj inner
inp insert instantiate intro j jk k l1 l2 l3 lb le le_max_left le_rfl left let linarith line
lineTab lineValid linter lo local_count_checked ma marked markedProfile markedUses marks
marksBound max max_eq_left mb mb' mean mem mem_closedBall mem_coe mem_erase mem_image mem_insert
mem_insert_self mem_support mix mixed mixedACert mixedBCert mp mul_sum n namespace nlinarith nm
noncomputable norm norm2 norm2_eq norm_num nsmul_eq_mul obtain ok one_mul one_pow only open p
pair pairCost pairSum pairs_as_double pass14 patch patchSet pay phys phys' piece poly_eq pos
positive pow_nonneg powersetCard pp price price_eq prices print profile prop21_distances
prop21_finite prop21_via_local proposition_2_1 pure pureCostQ pureF pureGrams purePass pureSum
push q qc quartet r rcases real_inner_self_eq_norm_sq realized_iff refine rfl rhs rhs_bounds
rhs_lt right ring row rows rw rwa s sE sW scalarRow scoped second secondCheck secondData
secondData_consts secondData_prices secondSigns section set_option show simp simpa split_ifs
sqrt_lt_sqrt sqrt_sq structure sub sub_zero subset subset_union_left sumA sumB sumBound sumPairs
sum_add_distrib sum_congr sum_const sum_image sum_le_sum sum_le_tsum sum_nonneg sum_sub_distrib
summ summable_of_hasFiniteSupport supp support symm s₁ s₂ t table14 then theorem third threeSum
toMarked toPure triple ts two u unfold unit unit_eq univ unusedSectionVars unweighted using v
val valid variable v₀ weight where with x y z zonal_pos ζ η ι ℕ ℝ
""".split())

# SHA-256 of the statement texts printed by audit/Audit.lean.
STATEMENTS = {
    "TYPE LiLeanCheck.W": "0ac128e452bda2083d6fe23b359326c7001a9045f2d439d96fe137b16d18f1d5",
    "VALUE LiLeanCheck.W": "a9dc916c34b835b3a4a5e218fed9633e8db1753546f0d7205e3d54e4c170602d",
    "TYPE LiLeanCheck.Gstar": "af418252e5347924d14667858a44bc083840a7b2f543b946502a1996678a0a5b",
    "VALUE LiLeanCheck.Gstar": "96d9ecaeae78785c2e5f1e65ed58e615889bbd4180fa70521e4a8aa64afda06d",
    "TYPE LiLeanCheck.Gstar_nonneg": "0d60bb2642afd15fc8533a69734adf6e0efeaa9aad3625b78068abbb6364a84a",
    "TYPE LiLeanCheck.pureCostQ": "a1e7fbc4079c295a89d2a33352f77b184f982b9cb123f561b7d3b93c9f632806",
    "TYPE LiLeanCheck.marksBound": "7a89be49531b7d0c790cc613edbcc950fa90006e079d1de5b242c4b9c8df575c",
    "TYPE LiLeanCheck.Q_general": "2d3ceae1f49c155b59df6f526bfdf9dc2c7e2f25cd2ce84db2813473a7040233",
    "TYPE LiLeanCheck.P_general": "8c321a14180ecc6f925df3882063028a56efb6fb888ea2aacb8d2a3580c7386c",
    "TYPE LiLeanCheck.pairSum": "7ae262741253e0ad6b274cf79b67326ad1b0b23b277b41b560a7072878e9d9aa",
    "TYPE LiLeanCheck.realized_iff": "e962aa865cb0664a6fd4e3399b2f8064973895d7b5cb033bbfefcc2b872af6af",
    "TYPE LiLeanCheck.between_iff": "60a958e28b26b1e62905d1c070f29a4ec40473a4859eeecac5e4c42ed3741b96",
    "TYPE LiLeanCheck.norm2_eq": "2473021767caab41ae113b83df69db7da8d9ee1c1ccfd5b4dda1c5a52d9f63b0",
    "TYPE LiLeanCheck.energy_eq": "5c07b283f31ef1deaa992ad9674dd4c638cf8b7e2eac9b26ca1f81fdf2f3b244",
    "TYPE LiLeanCheck.chebyshev_step": "e780822c541c06bddb609642e42ec9464c75c31e355985422cf306e284c701fb",
    "TYPE LiLeanCheck.chebyshev_start": "58c5af7730af9b443ea023f37b310fa4c4c318647b7e846b5b8cb0f35bf5dca6",
    "TYPE LiLeanCheck.unit_eq": "32126d5e5e05ef4495e16d0f05fa35e92caf7881f2241e382ee2193c0bc18c05",
    "TYPE LiLeanCheck.M_eq": "b8442b51561edc3a682dce3366b4406c90b5de869e5290b4eb9f536ec98e1e13",
    "TYPE LiLeanCheck.floor_iff": "9c8f5cacb4a79426677858b1620e3de388002a1cee248c01fca096729df3aa45",
    "TYPE LiLeanCheck.secondData": "e76c9372c1c80e05da394275e26e73883d0c15a570bb63f8482d606c5cc01588",
    "VALUE LiLeanCheck.secondData": "f29d9f01d723eb7c982d6a07b6887d1d26d9378392cea593ca399b03d133c474",
    "TYPE LiLeanCheck.Hyp": "7b749c4695f098fba3a872bea12b6c016e75a8aadfa830fb4481d1a0b7bfab43",
    "CTOR LiLeanCheck.Hyp.mk": "c02a3521ec1f88e62e7f0756de1ac33c04d83806ae51d0adb2867229f3cdcb32",
    "TYPE LiLeanCheck.secondSigns": "3f11636f71e1067c5e2e48f74237f85e01be286028a56a75b584febf82699717",
    "TYPE LiLeanCheck.secondData_consts": "9aba5c4d4913e9374e2b3fcbc9fbf4e29a008d7f3110bdf38726af27bc1b7b7c",
    "TYPE LiLeanCheck.secondData_prices": "4fa978570a211848763ab50551316e923c98068a4bb316a6745b79aa23b66cdf",
    "TYPE LiLeanCheck.rhs": "4ba2c9e5479175bce6bd51eeefe70414e0dc04a4be7176694cba85f961ca59c9",
    "VALUE LiLeanCheck.rhs": "14b39ccd24abc64cc7eec4dea3a54034082ca627d42a81422bfcb05422dbdcdc",
    "TYPE LiLeanCheck.rhs_bounds": "ff6ca76b4ad8cf5e37735f73cb8f16d6dcb061dfdad2beabc3eeb960eeb1fd92",
    "TYPE LiLeanCheck.rhs_lt": "8151395ce71bdb585ad2a00848d5556530d121600be2316e5ca874584df45249",
    "TYPE LiLeanCheck.Q_face": "ec5d796d1fc195993b411bea03115f253883183cd7ac01f49d1b93531e0c085c",
    "TYPE LiLeanCheck.P_face": "9a97084908d1e338a3b8166e949a94fe7273bb3364aedaf4cc0aedb3bc28972d",
    "TYPE LiLeanCheck.Gstar_face_nonneg": "749bffcf1fb68d22d4d1a105b7668e5f27bdea6f943c0dcb00460d2a9599367d",
    "TYPE LiLeanCheck.pairs_as_double": "78908411a62e4ccd7e18c0adf919ac7c4842637e81b974b378727d0964f85935",
    "TYPE LiLeanCheck.PY_face": "e9cfc8cbad5ed26e5615c150d59dc228e62fe39eb659d9aa93f5c45ddf7d0750",
    "TYPE LiLeanCheck.Y_lower": "789a1b7600d4d9bbc6994f81c5da8e974c0182fe0d2028f6f2261edea64286f6",
    "TYPE LiLeanCheck.W_triple": "8cc09243fe96a01cc3986af9380fbe5472bcc582639b66bb0bdfdc0aae1c4e7a",
    "TYPE LiLeanCheck.secondCheck": "b250ae013d5da18465b9b7b1b296dc134f053a114fee7002a28f7e768b5c48a7",
    "TYPE LiLeanCheck.Q_named": "ee90c35b440ac4fd544ae7dd35449a437c7695e8b5655af1e620f3e2a14cbb6a",
    "TYPE LiLeanCheck.Gstar_named_nonneg": "c896d72b533521ed2cf201da5219dd3284804c9e7b9ed054bb1721454fa05e15",
    "TYPE LiLeanCheck.P_named": "7fff945e7f22351828e0907edd3537638e949842f83ab6f77dd68afde8d1e0ad",
    "TYPE LiLeanCheck.P_explicit": "b035f510f3f4beb0a3359a7bb503d57a8357448f44e2e0281385d7ca0044268a",
    "TYPE LiLeanCheck.Q_explicit": "6288af0a98f86c9faae2748969e4beac9689ac0a86b3bdba4a043658f7300c8a",
    "TYPE LiLeanCheck.PY_lower": "77b34399e36969588e61dc1e85485fe5ccce6690d712236aa9ad8d5a327866e3",
    "TYPE LiLeanCheck.W_tables": "9ae13c3932ab677f09fd4b5db29ebe5982075a393500989d61def4167d3e219f",
    "TYPE LiLeanCheck.W_named_tables": "653f04c7f805fcbcdafed4981ef3f1da4567eaa84ba6e1581d963d28799b7d0f",
    "TYPE LiLeanCheck.scalarRow": "74919dcbc93128d9b99074bb2c2c490b17db7f8e4fab3435186a1b47632dae1d",
    "TYPE LiLeanCheck.prop21_finite": "5c4e3e01b94adf6ea6250b3e835199de51ad82d27c619948e195d4e143ed60e0",
    "TYPE LiLeanCheck.prop21_distances": "6a71ebc2a7205ce4806f9ec86c2d1400997cde795a85d282e21f52a1476be842",
    "TYPE LiLeanCheck.prop21_via_local": "5c4e3e01b94adf6ea6250b3e835199de51ad82d27c619948e195d4e143ed60e0",
    "TYPE D4.Global.local_count_checked": "5c24abb022bf10ad38fe649d635f922103634c51e24ac85fe20b24cba20bc15a",
    "TYPE SpherePacking.proposition_2_1": "f5ff65be1ba0c3960fbead13d369e4559744476393165e133aa6755dfb494670",
}

# The constants of each compiled module: its declarations and those that Lean generates for them.
LOCALS = {
    "QPGeneral": (
        "LiLeanCheck.Gstar", "LiLeanCheck.Gstar_nonneg", "LiLeanCheck.P_general",
        "LiLeanCheck.Q_general", "LiLeanCheck.W", "LiLeanCheck.W._proof_1", "LiLeanCheck.W._proof_2",
        "LiLeanCheck.W.eq_1", "LiLeanCheck.marksBound", "LiLeanCheck.pairSum", "LiLeanCheck.pureCostQ",
        "LiLeanCheck.pureCostQ._simp_1_2",
    ),
    "Pins": (
        "LiLeanCheck.M_eq", "LiLeanCheck.between_iff", "LiLeanCheck.chebyshev_start",
        "LiLeanCheck.chebyshev_step", "LiLeanCheck.energy_eq", "LiLeanCheck.floor_iff",
        "LiLeanCheck.norm2_eq", "LiLeanCheck.realized_iff", "LiLeanCheck.unit_eq",
    ),
    "QPNamedA": (
        "D4.Forms.marked.eq_1", "D4.Forms.mixedA.congr_simp", "D4.Forms.mixedB.congr_simp",
        "D4.Tuple.Row.prices.eq_1", "D4.Tuple.Row.profile.eq_1", "LiLeanCheck.Gstar_face_nonneg",
        "LiLeanCheck.Hyp", "LiLeanCheck.Hyp.aux", "LiLeanCheck.Hyp.card24", "LiLeanCheck.Hyp.card54",
        "LiLeanCheck.Hyp.casesOn", "LiLeanCheck.Hyp.disj", "LiLeanCheck.Hyp.inner",
        "LiLeanCheck.Hyp.marks", "LiLeanCheck.Hyp.mixed", "LiLeanCheck.Hyp.mk",
        "LiLeanCheck.Hyp.mk._flat_ctor", "LiLeanCheck.Hyp.norm", "LiLeanCheck.Hyp.phys",
        "LiLeanCheck.Hyp.rec", "LiLeanCheck.Hyp.recOn", "LiLeanCheck.PY_face", "LiLeanCheck.P_face",
        "LiLeanCheck.Q_face", "LiLeanCheck.W_triple", "LiLeanCheck.Y_lower",
        "LiLeanCheck.pairs_as_double", "LiLeanCheck.rhs", "LiLeanCheck.rhs._proof_1",
        "LiLeanCheck.rhs._proof_2", "LiLeanCheck.rhs._proof_3", "LiLeanCheck.rhs._proof_4",
        "LiLeanCheck.rhs.eq_1", "LiLeanCheck.rhs_bounds", "LiLeanCheck.rhs_lt",
        "LiLeanCheck.secondData", "LiLeanCheck.secondData_consts", "LiLeanCheck.secondData_prices",
        "LiLeanCheck.secondSigns",
    ),
    "QPNamed": (
        "LiLeanCheck.Gstar_named_nonneg", "LiLeanCheck.PY_lower", "LiLeanCheck.P_explicit",
        "LiLeanCheck.P_named", "LiLeanCheck.Q_explicit", "LiLeanCheck.Q_named",
        "LiLeanCheck.W_named_tables", "LiLeanCheck.W_tables", "LiLeanCheck.secondCheck",
        "LiLeanCheck.secondData.congr_simp",
    ),
    "QPScalar": (
        "LiLeanCheck.scalarRow",
    ),
    "Prop21Gate": (
        "LiLeanCheck.prop21_distances", "LiLeanCheck.prop21_finite",
        "LiLeanCheck.prop21_finite._simp_1_1", "LiLeanCheck.prop21_via_local",
    ),
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualified(name):
    return name if "." in name else "LiLeanCheck." + name


def expected_report(name):
    return f"'{qualified(name)}' depends on axioms: [{', '.join(AXIOMS)}]"


def strip_comments(text):
    """Blank out nested block comments and line comments, keeping line breaks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
            out.append("  ")
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
            out.append("  ")
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "Unterminated comment")
    return "".join(out)


def screen(folder):
    """Refuse any module text that could do more than declare the recorded results."""
    files = sorted(p.name for p in folder.glob("*.lean"))
    require(files == sorted(m + ".lean" for m in ORDER), f"Unexpected set of modules: {files}")
    for m in ORDER:
        code = strip_comments((folder / (m + ".lean")).read_text(encoding="utf-8"))
        imports, declared, printed = [], [], []
        for n, line in enumerate(code.splitlines(), 1):
            where = f"{m}.lean:{n}"
            bad = sorted(set(line) - SYMBOLS - {c for c in line if c.isalnum() or c == "_"})
            if bad:
                raise SystemExit(f"{where}: character {bad[0]!r} is not allowed")
            words = WORD.findall(line)
            for word in words:
                require(word not in FORBIDDEN, f"{where}: forbidden word {word!r}")
                require(word in WORDS, f"{where}: word {word!r} is not in the recorded list")
            if not line.strip():
                continue
            if line[0].isspace():
                require("#" not in line and not COMMANDS & set(words),
                        f"{where}: command inside a declaration: {line.strip()[:60]!r}")
                continue
            require(HEADS.fullmatch(line.rstrip()), f"{where}: unexpected command {line[:60]!r}")
            require(line.rstrip() == "noncomputable section" or not COMMANDS & set(words[1:]),
                    f"{where}: a second command on one line: {line[:60]!r}")
            require("#" not in line or line.startswith("#print axioms "),
                    f"{where}: unexpected command {line[:60]!r}")
            head = line.split()
            if head[0] == "import":
                imports.append(head[1])
            elif head[0] in ("theorem", "def", "structure"):
                declared.append(head[1])
            elif head[0] == "#print":
                printed.append(head[2])
        require(tuple(imports) == IMPORTS[m], f"{m}.lean: unexpected imports {imports}")
        require(tuple(declared) == DECLARED[m], f"{m}.lean: unexpected declarations {declared}")
        require([qualified(n) for n in printed] == [qualified(n) for n in PRINTED[m]],
                f"{m}.lean: unexpected axiom reports {printed}")
    print(f"Screened {len(ORDER)} modules: {len(AUDIT) - len(EXTERNAL)} declarations")


def check_coverage(paper):
    require(len(set(AUDIT)) == len(AUDIT), "Repeated audit name")
    require(PAPER <= set(AUDIT), f"Missing from axiom audit: {sorted(PAPER - set(AUDIT))}")
    if paper is None:
        print("Checked the recorded paper inventory (no TeX source supplied)")
        return
    tex = re.sub(r"(?<!\\)%.*", "", paper.read_text(encoding="utf-8"))
    paragraphs = re.split(r"\n[ \t]*\n", tex)
    parts = [p for p in paragraphs if re.search(r"\\id\{lean/\w+\.lean\}", p)]
    _, start, rest = tex.partition(r"\subsection{Li's inputs}")
    section, end, _ = rest.partition(r"\subsection{Jaswal's inputs}")
    require(len(parts) == 2 and start and end, "Missing Lean passages in the paper")
    ids = re.findall(r"\\id\{([^{}]+)\}", "\n".join([*parts, section]))
    names = {s.replace(r"\_", "_") for s in ids if not s.startswith("lean/")} - set(AXIOMS)
    require(names == PAPER, f"Paper inventory differs: {sorted(names ^ PAPER)}")
    print(f"Checked {len(names)} declaration names against the paper")


def check_build(d4):
    """Check Li's build and return the compiler, its environment and the object directory."""
    build = d4 / "d4-kernel-build"
    src = d4 / "lean"
    cfg = json.loads((build / "config.json").read_bytes())
    require(digest(src / "scripts/manifest.json") == MANIFEST == cfg["manifest"],
            "Wrong Li source inventory or build")
    require(Path(cfg["root"]).resolve() == src, "Use the original build location")
    data = {
        "Bernstein": ("CountPurePieceII", "CountPureFaceII"),
        "LocalCount": ("CountEdgeII", "PriceII", "CountColumns", "CountCosts"),
    }
    for section, names in data.items():
        for name in names:
            copy = HERE.parent / "distant/li" / (name + ".lean")
            original = src / "SpherePacking" / section / copy.name
            require(copy.read_bytes() == original.read_bytes(), f"Data mismatch in {copy.name}")
    lines = (build / "audit/closure.tsv").read_text().splitlines()
    rows = [line.split("\t") for line in lines if line.startswith("MODULE\t")]
    totals = [sum(int(r[i]) for r in rows) for i in range(2, 7)]
    require(lines[-1:] == ["END_CLOSURE"] and len(rows) == 1752
            and totals == [49290, 35245, 0, 0, 0], "Unexpected closure audit")
    li_modules = check_objects(build)
    require(not li_modules & set(ORDER), "A local module name is also a module of Li's build")
    for m in ORDER:
        require(all(i in li_modules or i in ORDER[:ORDER.index(m)] for i in IMPORTS[m]),
                f"{m}.lean imports a module that is neither in Li's build nor local")
    cc = cfg["compiler"]
    lean = Path(cc["lean"])
    require(digest(lean) == cc["lean_sha256"], "Lean executable changed")
    # Nothing from the calling environment reaches Lean, so no LD_* or LEAN_* setting applies.
    env = {"LEAN_SYSROOT": str(lean.parents[1]), "LEAN_NUM_THREADS": "1"}
    return lean, env, [str(build / "obj"), *cc["libraries"]]


def check_objects(build):
    """Compare the compiled modules of Li's build with Li's receipts and verified.json."""
    require((build / "verified.json").is_file(),
            "d4-kernel-build/verified.json is missing. Let Li's driver finish first")
    verified = json.loads((build / "verified.json").read_bytes())
    receipts = verified.get("receipts") if isinstance(verified, dict) else None
    require(isinstance(receipts, dict) and len(receipts) == 1752 and verified.get("manifest") == MANIFEST,
            "verified.json does not belong to this build")
    obj = build / "obj"
    require(sorted(p.name for p in obj.iterdir()) == sorted(m + ".olean" for m in receipts),
            "The compiled modules of Li's build differ from those listed in verified.json")
    for m, expected in receipts.items():
        path = build / "receipts" / (m + ".json")
        require(path.is_file(), f"The receipt of {m} is missing")
        record = path.read_bytes()
        require(hashlib.sha256(record).hexdigest() == expected, f"The receipt of {m} differs from verified.json")
        receipt = json.loads(record)
        with open(obj / (m + ".olean"), "rb") as f:
            found = hashlib.file_digest(f, "sha256").hexdigest()
        require(isinstance(receipt, dict) and receipt.get("module") == m and receipt.get("object") == found,
                f"The compiled module {m} differs from its receipt")
    print(f"Checked {len(receipts)} compiled modules of Li's build against their receipts")
    return set(receipts)


def check_sources():
    for name, expected in SOURCES.items():
        require(digest(HERE / name) == expected, f"lean/{name} differs from the recorded file")
    print(f"Checked the SHA-256 digests of {len(SOURCES)} files")


def run_lean(lean, env, cwd, file, *options):
    """Compile one module and return its information messages."""
    cmd = [lean, "-j1", "-s65536", "-DautoImplicit=false", "--json", file, *options]
    run = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    reports = []
    for line in run.stdout.splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            raise SystemExit(f"{file}: unexpected Lean output: {line}")
        require(isinstance(msg, dict) and isinstance(msg.get("data"), str),
                f"{file}: malformed diagnostic: {line}")
        if msg.get("severity") != "information":
            pos = msg.get("pos", {})
            raise SystemExit(f"{file}:{pos.get('line')}:{pos.get('column')}: "
                             f"{msg.get('severity')}: {msg['data']}")
        reports.append(msg["data"])
    require(run.returncode == 0, f"{file}: Lean exited with status {run.returncode}")
    return reports


def compile_modules(lean, env, path, out):
    env = dict(env, LEAN_PATH=os.pathsep.join([str(out), *path]))
    reports = {}
    for m in ORDER:
        print("Compiling", m, flush=True)
        reports[m] = run_lean(lean, env, HERE, m + ".lean", "-o", str(out / (m + ".olean")))
    return reports


def run_audit(lean, env, path, out):
    """Run audit/Audit.lean on the compiled modules and return its output lines."""
    print(f"Auditing {len(AUDIT)} declarations by kernel replay", flush=True)
    env = dict(env, LEAN_PATH=os.pathsep.join(path))
    cmd = [lean, "-s65536", "--run", str(HERE / "audit/Audit.lean"), str(out), ",".join(ORDER),
           *map(qualified, AUDIT)]
    run = subprocess.run(cmd, cwd=out, env=env, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = run.stdout.splitlines()
    if run.returncode != 0 or lines[-1:] != ["END"]:
        start = next((i for i, line in enumerate(lines) if "uncaught exception" in line), len(lines) - 1)
        detail = " ".join(" ".join(lines[max(start, 0):]).split())
        raise SystemExit(f"Audit failed with status {run.returncode}: {detail[:400]}")
    return lines


def check_audit(lines):
    rows = [line.split("\t") for line in lines]
    imports = {r[1]: tuple(i for i in r[2].split(",") if i != "Init") for r in rows if r[0] == "IMPORTS"}
    require(imports == IMPORTS, f"Compiled imports differ from the sources: {imports}")
    require(["CONTROL", "declTypeMismatch"] in rows, "The kernel control did not run")
    replayed = [r[1] for r in rows if r[0] == "REPLAY"]
    require(replayed == list(ORDER), f"Unexpected replay order: {replayed}")
    local = [r for r in rows if r[0] == "LOCAL"]
    require(len(local) == 1, "No summary of the local constants")
    require(local[0][2] == f"[{', '.join(AXIOMS)}]",
            f"Unexpected axioms among the {local[0][1]} local constants: {local[0][2]}")
    found = {m: [] for m in ORDER}
    for r in rows:
        if r[0] == "CONST":
            require(len(r) == 3 and r[1] in found, f"Unexpected constant line: {r}")
            found[r[1]].append(r[2])
    for m in ORDER:
        added, missing = sorted(set(found[m]) - set(LOCALS[m])), sorted(set(LOCALS[m]) - set(found[m]))
        require(not added and not missing and len(found[m]) == len(LOCALS[m]),
                f"{m}: constants differ from the record, added {added[:4]}, missing {missing[:4]}")
    counts = {r[1]: r[2] for r in rows if r[0] == "REPLAY"}
    require(all(counts[m] == str(len(LOCALS[m])) for m in ORDER)
            and local[0][1] == str(sum(map(len, LOCALS.values()))), "Unexpected count of local constants")
    reports = [line for line in lines if line.startswith("'")]
    require(len(reports) == len(AUDIT), f"Expected {len(AUDIT)} axiom reports, got {len(reports)}")
    for name, report in zip(AUDIT, reports):
        require(report == expected_report(name), f"Unexpected axiom report for {name}: {report}")
    texts = {f"{r[0]} {r[1]}": hashlib.sha256(r[2].encode()).hexdigest()
             for r in rows if r[0] in ("TYPE", "VALUE", "CTOR")}
    changed = sorted(k for k in set(texts) | set(STATEMENTS) if texts.get(k) != STATEMENTS.get(k))
    require(not changed, f"Statements differ from the record: {changed[:6]}")
    print(f"Replayed {local[0][1]} constants as recorded. The kernel accepted all of them and refused the control")
    print(f"Checked {len(texts)} statement digests")
    return reports


def check_printed(reports):
    for m, names in PRINTED.items():
        got = reports[m]
        require(len(got) == len(names), f"{m}.lean: expected {len(names)} axiom reports, got {len(got)}")
        for name, report in zip(names, got):
            require(report == expected_report(name), f"{m}.lean: unexpected axiom report for {name}: {report}")


def check(d4, paper=None):
    check_coverage(paper)
    lean, env, path = check_build(d4)
    check_sources()
    screen(HERE)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp).resolve()
        printed = compile_modules(lean, env, path, out)
        reports = check_audit(run_audit(lean, env, path, out))
    check_printed(printed)
    for report in reports:
        print(report)
    print(PASSLINE)


if __name__ == "__main__":
    require(len(sys.argv) in (2, 3),
            "Use python3 -IBS lean/check.py /path/to/preprints/D4 [path/to/main.tex]")
    sibling = HERE.parent.parent / "main.tex"
    paper = Path(sys.argv[2]) if len(sys.argv) == 3 else (sibling if sibling.exists() else None)
    check(Path(sys.argv[1]).resolve(), paper)
