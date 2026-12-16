/-
# Yes, and …, but …  — Gödel and Turing, machine-checked

Read in this order:

1. `Diagonal`              — the one argument behind everything, and where it stops working
2. `Turing.Classic`        — the halting problem is undecidable (three proofs)
3. `Turing.ManyValued`     — halt / loop / STOP deciders with 3, 4, n outputs
4. `Turing.Total`          — languages where everything halts, and what they lose
5. `Turing.Probabilistic`  — coin flips, confidence scores, average case
6. `Godel.Incompleteness`  — the first incompleteness theorem (Gödel–Rosser), and its holes
7. `Godel.Second`          — the second incompleteness theorem (via Löb)
8. `Godel.ZeroAndNot`      — "what if zero and not are the same operator?"
9. `Godel.Escapes`         — complete theories that really exist

`Audit` prints the axioms every headline theorem depends on.
-/
import YesAndBut.Diagonal
import YesAndBut.Turing.Classic
import YesAndBut.Turing.ManyValued
import YesAndBut.Turing.Total
import YesAndBut.Turing.Probabilistic
import YesAndBut.Godel.Incompleteness
import YesAndBut.Godel.Second
import YesAndBut.Godel.ZeroAndNot
import YesAndBut.Godel.Escapes
