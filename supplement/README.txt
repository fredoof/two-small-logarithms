Two small logarithms | Exact computations for Appendices A and B | 6 December 2026

Unzip into a writable directory and run the commands there. Use Python 3 with assertions enabled and Node.js.
Tested with Python 3.14.3 (standard library only) and Node.js 24.13.1. No additional packages are required.
These are exact arithmetic and outward interval checks of finite inequalities and identities. The mathematical proofs are in the paper.
Times below are approximate, measured on one Windows laptop. EXPECTED contains the complete standard output of each command.

python m2_sharp.py --fine 4 --uniform --table
  Lemma 22 and Table 2. Checks the uniform constants 19 and 45 and prints the raw and reduced bounds for all 45 pairs.  (about 1 min)
  Last line   pair 9 10 637209 637209 305075450 305075450

node recompute_tables.mjs
  Lemma 10. Selects centred radii, bounds 16 ratio intervals and prints the four-term and quadratic cutoffs for 45 pairs.  (under 1 s)
  Last line   PASS: 16 closed ratio intervals; 45 pairs

node recompute_tables.mjs --comparisons
  Lemma 10 and Appendix B.1. Adds Sorokin's direct test, two unscaled Kawashima tests and Galochkin's Corollary (16) for b = 2, 3, 10.  (about 1 s)
  Last line begins "Galochkin all quadratics b=10 " followed by the 3,383-digit integer in EXPECTED/03-comparisons.txt (first 29241987, last 21971362).

python verify_bounds.py
  Lemma 10. Checks the strict inequalities for the stored radii on 16 intervals and for 45 pairs.  (about 4 s)
  Last line   VERIFIED 16 continuous ratio slabs, 45 integer pairs, SHA256 61c4c2c91954b64d4f736652304812e7d2646fd794fa8d885bb7ff21f8a51f4c

python compare_m3.py
  Table 1. Computes the full integer comparisons, including the all-integer tails, and regenerates comparison_full.csv.
  When gmpy2 is installed, m3_sources/exact_bounds.py uses it for exact integer arithmetic, including floors of roots, and for Newton estimates checked by rational inequalities.
  Without gmpy2, the standard library produces the same CSV bytes and summary line in about 47 min, compared with about 1 min with gmpy2 (70.9 s measured).
  Last line   PASS: comparison_full.csv regenerated for all 45 pairs.

node verify.mjs --verify
  Theorem 3 and Proposition 40. Checks the bands, root discs, endpoint prices, polynomial and rank identities, and finite transfer comparisons.  (about 1 min 40 s)
  Last line   79 [-0.006177714416057142,-0.006177714416057141]

node review_checks.mjs --verify
  Proposition 40. Recomputes the 6,832 individual price intervals and checks their minima for 61 integers N.  (about 1 min 40 s)
  Last line   FINITE CHECKS PASSED. 6832 stored individual intervals and 61 fine minima; 6 neighboring branches; 2 defining-row transitions of 1004 units, 6 finite transfer/phase comparisons; 60 census points and 117 target prices; mixed prime 53.

mixed_neighbor.json, neighbor_transfer.json and target_117.tsv are neighbouring-shape controls that the proofs do not use.
The eight-index field of the full CSV records eight of the nine indices in the paper. The additional index on the (1,2) ray is 79.
SHA256SUMS gives the SHA-256 digest of every other file. The full integer CSV uses its original CRLF record endings.

Changed for the supplement
compare_m3.py reads the extracted numbers in comparison_inputs.json and writes only the full integer CSV.
verify_bounds.py replaces its authorship description with "Second implementation of the same check, by the same author as the first."
recompute_tables.mjs replaces its original run instruction with "Run in this directory with node recompute_tables.mjs."

Files in this archive
README.txt SHA256SUMS
m2_sharp.py m2_circles.json recompute_tables.mjs verify_bounds.py contour_radii.json
compare_m3.py comparison_inputs.json comparison_full.csv m3_sources/exact_bounds.py
verify.mjs transfer_tie.mjs block2_certificate.json review_checks.mjs grid_6832.json
neighbor_replay.mjs mixed_neighbor.json neighbor_transfer.json target_117.tsv
EXPECTED/01-sharp.txt EXPECTED/02-centred.txt EXPECTED/03-comparisons.txt EXPECTED/04-radii.txt
EXPECTED/05-integers.txt EXPECTED/06-endpoints.txt EXPECTED/07-grid.txt
