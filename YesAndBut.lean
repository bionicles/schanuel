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
10. `Growing`              — can a system that keeps growing outrun Gödel?
11. `Turing.Estimates`     — estimates of halting without error bars; Chaitin's theorem
12. `Turing.Beyond`        — busy beavers; computers strictly beyond Turing, and their diagonal
13. `Zeta`                 — the zeta function, -1/2, and the mirror at 1/2
14. `Turing.Finite`        — the machines we can build: finite memory, decidable halting
15. `Godel.Rules`          — what if the rules are wrong? contraction, explosion

`Audit` prints the axioms every headline theorem depends on.
-/
module

public import YesAndBut.Diagonal
public import YesAndBut.Turing.Classic
public import YesAndBut.Turing.ManyValued
public import YesAndBut.Turing.Total
public import YesAndBut.Turing.Probabilistic
public import YesAndBut.Godel.Incompleteness
public import YesAndBut.Godel.Second
public import YesAndBut.Godel.ZeroAndNot
public import YesAndBut.Godel.Escapes
public import YesAndBut.Growing
public import YesAndBut.Turing.Estimates
public import YesAndBut.Turing.Beyond
public import YesAndBut.Zeta
public import YesAndBut.Turing.Finite
public import YesAndBut.Godel.Rules
