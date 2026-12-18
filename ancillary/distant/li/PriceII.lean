import PriceExpansion

/-! Signed marked price II from s2cl3/low.json and s2cp3/split.json. -/
noncomputable section
namespace D4
namespace Short
namespace PriceII
open SignCheck Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def V (x : ℝ) : ℝ :=
  (-5346230225898429/576460752303423488:ℝ) * T 0 (unit 0.514846 x) +
  (4905414273750851/144115188075855872:ℝ) * T 1 (unit 0.514846 x) +
  (2688135028580555/1152921504606846976:ℝ) * T 2 (unit 0.514846 x) +
  (-2478561844083921/36893488147419103232:ℝ) * T 3 (unit 0.514846 x) +
  (785313475088193/4611686018427387904:ℝ) * T 4 (unit 0.514846 x) +
  (7370205514646945/73786976294838206464:ℝ) * T 5 (unit 0.514846 x) +
  (-6028478176213227/73786976294838206464:ℝ) * T 6 (unit 0.514846 x) +
  (5602539405859555/147573952589676412928:ℝ) * T 7 (unit 0.514846 x) +
  (-3288136545871095/147573952589676412928:ℝ) * T 8 (unit 0.514846 x) +
  (7350400323628455/590295810358705651712:ℝ) * T 9 (unit 0.514846 x) +
  (-4842895393019903/590295810358705651712:ℝ) * T 10 (unit 0.514846 x) +
  (6793222260968325/590295810358705651712:ℝ) * T 11 (unit 0.514846 x) +
  (-2662366494758447/1180591620717411303424:ℝ) * T 12 (unit 0.514846 x) +
  (5655593307205279/590295810358705651712:ℝ) * T 13 (unit 0.514846 x) +
  (-7726108897755425/2361183241434822606848:ℝ) * T 14 (unit 0.514846 x) +
  (8129375336536579/2361183241434822606848:ℝ) * T 15 (unit 0.514846 x) +
  (-4553763998609239/1180591620717411303424:ℝ) * T 16 (unit 0.514846 x)

def minor (x : ℝ) : ℝ :=
  (7292339138250989/144115188075855872:ℝ) * zonal 1 x +
  (4831919350676083/576460752303423488:ℝ) * zonal 2 x +
  (6879720517770865/2305843009213693952:ℝ) * zonal 3 x +
  (5401899873537343/2305843009213693952:ℝ) * zonal 4 x +
  (3133999129127903/18446744073709551616:ℝ) * zonal 5 x +
  (2930995744104523/18446744073709551616:ℝ) * zonal 11 x +
  (7179741873627279/590295810358705651712:ℝ) * zonal 15 x +
  (6783459047841465/73786976294838206464:ℝ) * zonal 21 x

def res : List ℤ := [6266386252457728943113789854014747529042755322764733117521968254632529423617139659463223568034120460162864856027, -166265420555528460026613857362895509194210172188218521657836446519146140788826412515454854864654712897631104921875, 304218294442523288154540350832569004924680735458611079567886684823520834101617688548551922760839141019933741430400000, 2767228595931036583410962348879575600400287168683206783144765161392937785492406562021500423716393816709487431883468750, -6616398154056787957828868030340099718314537006563164203373671945524330556396926282119771318859983691860556122483200000, -93171163672873314973159182672668297744671461898371375634414722097725502521953071789882658295918342246792406809235625000, 33685709087906058203742500850648465987270977477676405734011330450906779766905750000000000000000000000000000000000000000, 1110730774853579313807828212945446857928835684973403354459789388147858310323363983779854877077698575555068808272415750000, 350234263157800376080130110430908016588590717805712547062409332414000000000000000000000000000000000000000000000000000000, -6138414723259618606299806686228502197200527033054699059349918130025343329050391620475452184563918309175377933016010000000, -4023263359657033200333605869751832397442931363357385374000000000000000000000000000000000000000000000000000000000000000000, 16800618793336417952958185487680269117140108643299970487069396864437490112029764933999655647886405191520227553328020000000, 13132673183689289551799442903379487418575760000000000000000000000000000000000000000000000000000000000000000000000000000000, -23335449083492697277951295742139057996035269422731734771260610782939953644586399397460539306959330257856207933992016000000, -12793576935261915224250499135008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 23876024519206291646115255424791657354556069076832815044116444901205885478662246432007814947859909015398699965360736000000, -3497290750931895552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -30407565594322770996211399084034942026762983230778086082296555204757170076523803967431977045208509635776577395056640000000, 0, 14225761681554512746765566822940323755210752388668110447858037522693412901297686066634843062085852461182024512307200000000, 0, -2845152336310902549353113364588064751042150477733622089571607504538682580259537213326968612417170492236404902461440000000]

theorem res_ok0 :
    nonnegative (changeVar (-256000000) (-255242577) 256000000 res) = true := by
  decide +kernel

theorem res_ok1 :
    nonnegative (changeVar (-255242577) (-254485154) 256000000 res) = true := by
  decide +kernel

theorem res_ok2 :
    nonnegative (changeVar (-127242577) (-126485154) 128000000 res) = true := by
  decide +kernel

theorem res_ok3 :
    nonnegative (changeVar (-63242577) (-62485154) 64000000 res) = true := by
  decide +kernel

theorem res_ok4 :
    nonnegative (changeVar (-31242577) (-30485154) 32000000 res) = true := by
  decide +kernel

theorem res_ok5 :
    nonnegative (changeVar (-15242577) (-14485154) 16000000 res) = true := by
  decide +kernel

theorem res_ok6 :
    nonnegative (changeVar (-7242577) (-6485154) 8000000 res) = true := by
  decide +kernel

theorem res_ok7 :
    nonnegative (changeVar (-3242577) (-2485154) 4000000 res) = true := by
  decide +kernel

theorem res_ok8 :
    nonnegative (changeVar (-4970308) (-4212885) 8000000 res) = true := by
  decide +kernel

theorem res_ok9 :
    nonnegative (changeVar (-16851540) (-16094117) 32000000 res) = true := by
  decide +kernel

theorem res_ok10 :
    nonnegative (changeVar (-16094117) (-15336694) 32000000 res) = true := by
  decide +kernel

theorem res_ok11 :
    nonnegative (changeVar (-7668347) (-6910924) 16000000 res) = true := by
  decide +kernel

theorem res_ok12 :
    nonnegative (changeVar (-1727731) (-970308) 4000000 res) = true := by
  decide +kernel

theorem res_ok13 :
    nonnegative (changeVar (-3881232) (-3123809) 16000000 res) = true := by
  decide +kernel

theorem res_ok14 :
    nonnegative (changeVar (-3123809) (-2366386) 16000000 res) = true := by
  decide +kernel

theorem res_ok15 :
    nonnegative (changeVar (-1183193) (-425770) 8000000 res) = true := by
  decide +kernel

theorem res_ok16 :
    nonnegative (changeVar (-851540) (-94117) 16000000 res) = true := by
  decide +kernel

theorem res_ok17 :
    nonnegative (changeVar (-94117) (663306) 16000000 res) = true := by
  decide +kernel

theorem res_ok18 :
    nonnegative (changeVar (331653) (1089076) 8000000 res) = true := by
  decide +kernel

theorem res_ok19 :
    nonnegative (changeVar (544538) (1301961) 4000000 res) = true := by
  decide +kernel

theorem res_ok20 :
    nonnegative (changeVar (2603922) (3361345) 8000000 res) = true := by
  decide +kernel

theorem res_ok21 :
    nonnegative (changeVar (6722690) (7480113) 16000000 res) = true := by
  decide +kernel

theorem res_ok22 :
    nonnegative (changeVar (14960226) (15717649) 32000000 res) = true := by
  decide +kernel

theorem res_ok23 :
    nonnegative (changeVar (62870596) (63628019) 128000000 res) = true := by
  decide +kernel

theorem res_ok24 :
    nonnegative (changeVar (63628019) (64385442) 128000000 res) = true := by
  decide +kernel

theorem res_ok25 :
    nonnegative (changeVar (32192721) (32950144) 64000000 res) = true := by
  decide +kernel

theorem res_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 257423/500000) :
    0 ≤ evalP res x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [res, evalP]
  clear hi
  by_cases h0 : 256000000 * x < (-255242577:ℝ)
  · apply leaf res (-256000000) (-255242577) 256000000 res_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 256000000 * x < (-254485154:ℝ)
  · apply leaf res (-255242577) (-254485154) 256000000 res_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 128000000 * x < (-126485154:ℝ)
  · apply leaf res (-127242577) (-126485154) 128000000 res_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 64000000 * x < (-62485154:ℝ)
  · apply leaf res (-63242577) (-62485154) 64000000 res_ok3 <;> norm_num <;> linarith only [h2, h3]
  by_cases h4 : 32000000 * x < (-30485154:ℝ)
  · apply leaf res (-31242577) (-30485154) 32000000 res_ok4 <;> norm_num <;> linarith only [h3, h4]
  by_cases h5 : 16000000 * x < (-14485154:ℝ)
  · apply leaf res (-15242577) (-14485154) 16000000 res_ok5 <;> norm_num <;> linarith only [h4, h5]
  by_cases h6 : 8000000 * x < (-6485154:ℝ)
  · apply leaf res (-7242577) (-6485154) 8000000 res_ok6 <;> norm_num <;> linarith only [h5, h6]
  by_cases h7 : 4000000 * x < (-2485154:ℝ)
  · apply leaf res (-3242577) (-2485154) 4000000 res_ok7 <;> norm_num <;> linarith only [h6, h7]
  by_cases h8 : 8000000 * x < (-4212885:ℝ)
  · apply leaf res (-4970308) (-4212885) 8000000 res_ok8 <;> norm_num <;> linarith only [h7, h8]
  by_cases h9 : 32000000 * x < (-16094117:ℝ)
  · apply leaf res (-16851540) (-16094117) 32000000 res_ok9 <;> norm_num <;> linarith only [h8, h9]
  by_cases h10 : 32000000 * x < (-15336694:ℝ)
  · apply leaf res (-16094117) (-15336694) 32000000 res_ok10 <;> norm_num <;> linarith only [h9, h10]
  by_cases h11 : 16000000 * x < (-6910924:ℝ)
  · apply leaf res (-7668347) (-6910924) 16000000 res_ok11 <;> norm_num <;> linarith only [h10, h11]
  by_cases h12 : 4000000 * x < (-970308:ℝ)
  · apply leaf res (-1727731) (-970308) 4000000 res_ok12 <;> norm_num <;> linarith only [h11, h12]
  by_cases h13 : 16000000 * x < (-3123809:ℝ)
  · apply leaf res (-3881232) (-3123809) 16000000 res_ok13 <;> norm_num <;> linarith only [h12, h13]
  by_cases h14 : 16000000 * x < (-2366386:ℝ)
  · apply leaf res (-3123809) (-2366386) 16000000 res_ok14 <;> norm_num <;> linarith only [h13, h14]
  by_cases h15 : 8000000 * x < (-425770:ℝ)
  · apply leaf res (-1183193) (-425770) 8000000 res_ok15 <;> norm_num <;> linarith only [h14, h15]
  by_cases h16 : 16000000 * x < (-94117:ℝ)
  · apply leaf res (-851540) (-94117) 16000000 res_ok16 <;> norm_num <;> linarith only [h15, h16]
  by_cases h17 : 16000000 * x < (663306:ℝ)
  · apply leaf res (-94117) (663306) 16000000 res_ok17 <;> norm_num <;> linarith only [h16, h17]
  by_cases h18 : 8000000 * x < (1089076:ℝ)
  · apply leaf res (331653) (1089076) 8000000 res_ok18 <;> norm_num <;> linarith only [h17, h18]
  by_cases h19 : 4000000 * x < (1301961:ℝ)
  · apply leaf res (544538) (1301961) 4000000 res_ok19 <;> norm_num <;> linarith only [h18, h19]
  by_cases h20 : 8000000 * x < (3361345:ℝ)
  · apply leaf res (2603922) (3361345) 8000000 res_ok20 <;> norm_num <;> linarith only [h19, h20]
  by_cases h21 : 16000000 * x < (7480113:ℝ)
  · apply leaf res (6722690) (7480113) 16000000 res_ok21 <;> norm_num <;> linarith only [h20, h21]
  by_cases h22 : 32000000 * x < (15717649:ℝ)
  · apply leaf res (14960226) (15717649) 32000000 res_ok22 <;> norm_num <;> linarith only [h21, h22]
  by_cases h23 : 128000000 * x < (63628019:ℝ)
  · apply leaf res (62870596) (63628019) 128000000 res_ok23 <;> norm_num <;> linarith only [h22, h23]
  by_cases h24 : 128000000 * x < (64385442:ℝ)
  · apply leaf res (63628019) (64385442) 128000000 res_ok24 <;> norm_num <;> linarith only [h23, h24]
  apply leaf res (32192721) (32950144) 64000000 res_ok25 <;> norm_num <;> linarith only [h24, h]

#print axioms res_sign

theorem identity (x : ℝ) :
    evalP res x = 324658518666016157641378240819166937412426897810561150841494782455976068914508583964958212411993428256629838577664000000 * (V x - ((-0.155143:ℝ)/276 + (minor x+minor 1/23))) := by
  simp only [res,evalP,V,minor,zonal_diag]
  simp only [zonal,unit,T_zero, T_one, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16,U_one, U2, U3, U4, U5, U11, U15, U21]
  push_cast
  ring

variable {ι : Type*} {P : Finset ι} {t : ι → ι → ℝ}

theorem low (pos : Positive P t) : 0 ≤ harm P t minor := by
  have z : harm P t minor =
    (7292339138250989/144115188075855872:ℝ) * harm P t (zonal 1) +
    (4831919350676083/576460752303423488:ℝ) * harm P t (zonal 2) +
    (6879720517770865/2305843009213693952:ℝ) * harm P t (zonal 3) +
    (5401899873537343/2305843009213693952:ℝ) * harm P t (zonal 4) +
    (3133999129127903/18446744073709551616:ℝ) * harm P t (zonal 5) +
    (2930995744104523/18446744073709551616:ℝ) * harm P t (zonal 11) +
    (7179741873627279/590295810358705651712:ℝ) * harm P t (zonal 15) +
    (6783459047841465/73786976294838206464:ℝ) * harm P t (zonal 21) := by
    simp only [harm,minor,sum_add_distrib,← Finset.mul_sum]
  rw [z]
  linarith only [pos.simple 1, pos.simple 2, pos.simple 3, pos.simple 4, pos.simple 5, pos.simple 11, pos.simple 15, pos.simple 21]

#print axioms identity
#print axioms low

theorem floor [DecidableEq ι] (pos : Positive P t)
    (n : P.card = 24) (diag : ∀ i ∈ P, t i i = 1)
    (lo : ∀ i ∈ P, ∀ j ∈ P, -1 ≤ t i j) (cap : between P t 0.514846) :
    Marked.Floor P t V (-0.155143) := by
  refine priceFloor n diag lo cap (low pos) ?_
  intro x a b
  have g := res_sign a (show x ≤ 257423/500000 from by linarith only [b])
  rw [identity] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right g (by norm_num))

#print axioms floor
end PriceII
end Short
end D4
