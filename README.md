# Ancillary files for "The 24-cell conjecture for Voronoi cells of unit-ball packings"

Wren Aquila, December 2026.

The folder [`ancillary/`](ancillary/) holds the certificate inputs, the verification programs and the six Lean modules
cited as [Anc] in the paper. Its contents are identical to the release asset `ancillary.zip` of release `v1`.

Check the files against the paper before running anything:

    cd ancillary
    sha256sum MANIFEST    # must print b3ea40260abf58639b9f4a8244658a1b28a04c444fc38ecc4cf38657ae2c75ed
    sha256sum --quiet -c MANIFEST

The first digest is printed in Section 16 of the paper. Then follow `ancillary/README` (finite checks) and
`ancillary/lean/README` (Lean modules). Run the programs inside `ancillary/` only. `replay.sh` refuses any file
it does not expect, so keep logs and other files outside that folder.

The release asset `ancillary.zip` has SHA-256 f546d4819c0d51478bffc813f2c311472d57b6f95ad1b5ed2829a2905da692e1.

## Licence

The files in `ancillary/distant/li/` are unmodified copies from Kevin Li's development
(github.com/Felpix-Studios/sphere-packing, revision 7c17998e895690854512d486e44a824a00c4ee59) and remain under the
Apache License 2.0 with the notices in `ancillary/distant/li/NOTICE`. All other files are released under the
MIT License in `LICENSE`.
