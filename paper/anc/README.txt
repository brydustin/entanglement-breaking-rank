Programs for "Entanglement breaking rank and operator systems of powers of quantum channels"

Python 3 with numpy, scipy, and sympy. Singular for the .sing files. A C++ compiler with OpenMP.
Run everything from this folder. Numbers of lemmas and equations in comments and in the output
refer to earlier notes. The list below gives the place in the paper.

Used by proofs (exact arithmetic)
  cert_*.sing          Singular -q FILE < /dev/null         second proof in dimension five, polynomial identities
  centres.py           (uses red5.py)                       second proof in dimension five, orbits of Z_5^6
  phase_pair.py        d = 6:  phase_pair.py 6 3 5:1/4 flip=1,4
                       d = 7:  phase_pair.py 7 3 flip=1,4
                       d = 8:  phase_pair.py 8 3
                       d = 9:  phase_pair.py 9 4 flip=2,6
  classical_powers.cpp   g++ -O3; argument d (d <= 5)       classical channels
  classical_sparse.cpp   g++ -O3 -march=native -fopenmp; arguments d E Lmin, all supports for E = d*d

Tests that the proofs do not use
  triples.py, sums.py, meeting.py, star.py, end.py, facts_d3.py   dimension four (use common.py;
                       run triples.py before star.py)
  exact8.py, pow2.py   powers of two
  verify_d23.py        dimensions two and three
  limits.py            identities in the proof of the theorem on limits
  two_cycles.py        classical pairs that agree for many powers
  index_sharp.py       argument 7                           multiplicative index
  quantum4.py          pair of channels on M_4
  unital_pair.py, unital_pair.cpp (argument rmax)           unital pairs
  verify3.py           small_S2 25 3, families 25 3         dimension three (uses search3.py)
