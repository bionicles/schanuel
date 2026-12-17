/-
# Busy beavers, and computers beyond Turing

Two questions.

## 1. How long do you have to wait? (the busy beaver)

`busyBeaver n` is the number of steps after which every program among the first `n` that is
ever going to halt has halted. Knowing it turns halting into "run that long and look"
(`busyBeaver_decides`). So it cannot be computable (`busyBeaver_not_computable`), and more:
it exceeds **every** computable function at infinitely many `n` (`busyBeaver_outgrows`).

Nobody finds busy beaver values by running and waiting. They are found by *proving* that
the remaining machines never halt, one family of proofs at a time.

## 2. Is there a computer even one step beyond Turing?

**YES**, provably, as mathematics.

* A *trial-and-error machine* prints a guess, and is allowed to change its mind finitely many
  times. Its answer is whatever it settles on. Such machines compute everything Turing machines
  do (`limitComputable_of_computable`) and they solve the halting problem
  (`halting_limitComputable`), so they are strictly stronger (`trial_and_error_beyond_turing`).
* A machine with a *halting oracle* is strictly stronger too
  (`oracle_machines_beyond_turing`). Turing defined these himself, in 1939.

**AND** the first of these is not exotic. The halting estimate of the previous file *is* a
trial-and-error machine (`haltCount_limitComputable`). You have been running a hypercomputer
the whole time. It just never tells you when it has finished.

**BUT** the diagonal comes along. Trial-and-error machines have a question of their own that
no trial-and-error machine answers (`limitDiagonal_not_limitComputable`), and the same is true
of any model whatsoever in which programs can be handed to programs (`no_inverter`). There is
no top of the ladder.

Whether any *physical* device is a trial-and-error machine whose final answer can be read off,
or a halting oracle, is a question about physics. Nothing here settles it.
-/
module

public import YesAndBut.Turing.Estimates
public import Mathlib.Computability.RecursiveIn

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## 1. The busy beaver -/

/-- If the `k`-step guess is right about each of the first `n` programs, the `k`-step estimate
is the true count. -/
theorem haltCountBy_eq_of_settled {k n : ℕ}
    (h : ∀ i < n, (guess k (ofNat Code i) = true ↔ Halts (ofNat Code i))) :
    haltCountBy k n = haltCount n := by
  classical
  rw [haltCountBy_eq_card]
  unfold haltCount
  congr 1
  exact Finset.filter_congr fun i hi => h i (Finset.mem_range.1 hi)

open Classical in
/-- The **busy beaver** (running-time form) for the first `n` programs: the first moment at
which every one of them that will ever halt has halted. Radó's `S(n)` is the same idea, with
"Turing machines with `n` states" in place of "the first `n` programs". -/
noncomputable def busyBeaver (n : ℕ) : ℕ := Nat.find (haltCountBy_converges n)

open Classical in
theorem busyBeaver_spec (n : ℕ) : haltCountBy (busyBeaver n) n = haltCount n :=
  Nat.find_spec (haltCountBy_converges n) _ le_rfl

open Classical in
/-- Any step count that settles the first `n` programs is at least the busy beaver. -/
theorem busyBeaver_le {k n : ℕ} (h : haltCountBy k n = haltCount n) : busyBeaver n ≤ k :=
  Nat.find_min' (haltCountBy_converges n) fun _ hk' =>
    le_antisymm (haltCountBy_le_haltCount _ _) (h ▸ haltCountBy_mono hk' n)

/-- **Knowing the busy beaver decides halting.** Run a program for `busyBeaver n` steps. If it
is among the first `n` and has not halted by then, it never will. -/
theorem busyBeaver_decides {n i : ℕ} (hi : i < n) :
    Halts (ofNat Code i) ↔ guess (busyBeaver n) (ofNat Code i) = true :=
  count_pins_down_halting (busyBeaver_spec n) hi

/-- More programs can only take longer to settle. -/
theorem busyBeaver_mono : Monotone busyBeaver := fun _ _ hnn' =>
  busyBeaver_le (haltCountBy_eq_of_settled fun _ hi =>
    (busyBeaver_decides (lt_of_lt_of_le hi hnn')).symm)

/-- **The busy beaver outgrows every computable function**, infinitely often. Whatever
computable bound `m` you propose for "how long is long enough", there are arbitrarily large
`n` for which some program among the first `n` halts later than `m n`. -/
theorem busyBeaver_outgrows (m : ℕ → ℕ) (hm : Computable m) :
    ∀ N, ∃ n ≥ N, m n < busyBeaver n := by
  intro N
  obtain ⟨n, hn⟩ := estimate_always_lags (fun n => m (n + N))
    (hm.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)))
  refine ⟨n + N, Nat.le_add_left _ _, ?_⟩
  by_contra hle
  push Not at hle
  have h1 : busyBeaver n ≤ m (n + N) := (busyBeaver_mono (Nat.le_add_right n N)).trans hle
  have h2 : haltCountBy (m (n + N)) n = haltCount n :=
    le_antisymm (haltCountBy_le_haltCount _ _) (busyBeaver_spec n ▸ haltCountBy_mono h1 n)
  omega

/-- **The busy beaver is not computable.** -/
theorem busyBeaver_not_computable : ¬ Computable busyBeaver := fun h => by
  obtain ⟨n, -, hn⟩ := busyBeaver_outgrows busyBeaver h 0
  exact lt_irrefl _ hn

/-- **A sound proof system proves only finitely many busy beaver values.** Let `P (n, v)` mean
"the system proves that the busy beaver number for `n` is `v`". If a machine can list what the
system proves, and the system is never wrong, then it settles the busy beaver for finitely
many `n` and for no others.

The values still exist: `busyBeaver n` is a definite number for every `n`. What runs out is the
system's ability to say which number. A stronger system pushes the cut-off further and has a
cut-off of its own. -/
theorem busyBeaver_proved_finitely_often (P : ℕ × ℕ → Prop) (hP : REPred P)
    (sound : ∀ n v, P (n, v) → v = busyBeaver n) : {n | ∃ v, P (n, v)}.Finite := by
  obtain ⟨cp, hcp⟩ := re_exists_steps hP
  -- search the system's theorems for a value, then read off the halting count at that time
  have hev : Computable fun p : ℕ × ℕ =>
      evaln p.2.unpair.2 cp (encode (p.1, p.2.unpair.1)) := by
    have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hv : Computable fun p : ℕ × ℕ => p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hs : Computable fun p : ℕ × ℕ => p.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have h := primrec_evaln.to_comp.comp
      ((hs.pair (Computable.const cp)).pair (Computable.encode.comp (hn.pair hv)))
    exact h
  have hb : Computable fun p : ℕ × ℕ =>
      (evaln p.2.unpair.2 cp (encode (p.1, p.2.unpair.1))).isSome :=
    Primrec.option_isSome.to_comp.comp hev
  have hr : Partrec fun n : ℕ =>
      Nat.rfind (fun t => Part.some (evaln t.unpair.2 cp (encode (n, t.unpair.1))).isSome :
        ℕ →. Bool) :=
    Partrec.rfind hb.partrec
  have hfl : Computable₂ fun (n t : ℕ) => haltCountBy t.unpair.1 n :=
    haltCountBy_computable.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)) Computable.fst
  have hf : Partrec fun n : ℕ =>
      (Nat.rfind (fun t => Part.some (evaln t.unpair.2 cp (encode (n, t.unpair.1))).isSome :
        ℕ →. Bool)).map fun t => haltCountBy t.unpair.1 n :=
    hr.map hfl
  refine (exact_count_known_finitely_often _ hf fun n v hv => ?_).subset fun n hn => ?_
  · obtain ⟨t, ht, rfl⟩ := (Part.mem_map_iff _).1 hv
    have ht' : (evaln t.unpair.2 cp (encode (n, t.unpair.1))).isSome = true :=
      (Part.mem_some_iff.1 (Nat.rfind_spec ht)).symm
    have hP' : P (n, t.unpair.1) := (hcp _).2 ⟨_, ht'⟩
    rw [sound _ _ hP']
    exact busyBeaver_spec n
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨k, hk⟩ := (hcp _).1 hv
    show (Nat.rfind (fun t => Part.some (evaln t.unpair.2 cp (encode (n, t.unpair.1))).isSome :
      ℕ →. Bool)).Dom
    exact Nat.rfind_dom.2 ⟨Nat.pair v k, Part.mem_some_iff.2 (by
      simp only [Nat.unpair_pair]
      exact hk.symm), fun _ => trivial⟩

/-! ## 2. One step beyond Turing: machines that may change their mind -/

/-- The sequence of guesses `s` eventually stops changing, at the value `b`. -/
def SettlesOn {σ : Type} (s : ℕ → σ) (b : σ) : Prop := ∃ k₀, ∀ k ≥ k₀, s k = b

/-- A sequence of guesses settles on at most one value. -/
theorem SettlesOn.unique {σ : Type} {s : ℕ → σ} {b b' : σ} (h : SettlesOn s b)
    (h' : SettlesOn s b') : b = b' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  rw [← hk (max k k') (le_max_left _ _), hk' (max k k') (le_max_right _ _)]

/-- A function is **computable in the limit**, or computable by a *trial-and-error machine*
(Putnam 1965, Gold 1965), if a single ordinary program produces a sequence of guesses for each
input, and the guesses eventually stop changing at the right answer. The machine never
announces that it has finished. -/
def LimitComputable {α σ : Type} [Primcodable α] [Primcodable σ] (f : α → σ) : Prop :=
  ∃ g : ℕ → α → σ, Computable₂ g ∧ ∀ a, SettlesOn (fun k => g k a) (f a)

/-- **YES: nothing is lost.** Everything an ordinary computer computes, a trial-and-error
machine computes, by never changing its mind. -/
theorem limitComputable_of_computable {α σ : Type} [Primcodable α] [Primcodable σ] {f : α → σ}
    (hf : Computable f) : LimitComputable f :=
  ⟨fun _ a => f a, hf.comp Computable.snd, fun _ => ⟨0, fun _ _ => rfl⟩⟩

open Classical in
/-- The halting problem, as a yes/no function. -/
noncomputable def haltsBool (c : Code) : Bool := decide (Halts c)

theorem haltsBool_eq_true {c : Code} : haltsBool c = true ↔ Halts c := by
  classical
  simp [haltsBool]

/-- Turing's theorem, for the function `haltsBool`. -/
theorem haltsBool_not_computable : ¬ Computable haltsBool := fun h =>
  halting_undecidable (ComputablePred.computable_iff.2
    ⟨haltsBool, h, funext fun _ => propext haltsBool_eq_true.symm⟩)

/-- **A trial-and-error machine solves the halting problem.** Guess "loops", and change the
guess to "halts" if the program ever stops. The guess changes at most once and ends up
right. -/
theorem halting_limitComputable : LimitComputable haltsBool :=
  ⟨guess, guess_computable, fun c => by
    obtain ⟨k₀, hk₀⟩ := guess_converges c
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Bool.eq_iff_iff]
    exact (hk₀ k hk).trans haltsBool_eq_true.symm⟩

/-- **A model of computation strictly beyond Turing exists.** Trial-and-error machines compute
a function that no Turing machine computes. -/
theorem trial_and_error_beyond_turing :
    ∃ f : Code → Bool, LimitComputable f ∧ ¬ Computable f :=
  ⟨haltsBool, halting_limitComputable, haltsBool_not_computable⟩

/-- **AND: the halting estimate is such a machine.** The true halting count is not computable,
and it is computable in the limit: the estimates of the previous file are the guesses. -/
theorem haltCount_limitComputable : LimitComputable haltCount :=
  ⟨haltCountBy, haltCountBy_computable, haltCountBy_converges⟩

/-! ### BUT: the diagonal comes along -/

/-- Use the program `c` as a trial-and-error machine and feed it its own index: at stage `k` it
is run on the pair `(k, c)`. This says its guesses settle on "yes" (the value 1). -/
def SettlesOnYes (c : Code) : Prop :=
  ∃ k₀, ∀ k ≥ k₀, c.eval (Nat.pair k (encode c)) = Part.some 1

open Classical in
/-- The diagonal question for trial-and-error machines: "does this machine, asked about
itself, **fail** to settle on yes?" -/
noncomputable def limitDiagonal (c : Code) : Bool := decide (¬ SettlesOnYes c)

/-- **Trial-and-error machines have their own unsolvable problem.** No trial-and-error machine
answers the diagonal question about trial-and-error machines. One step beyond Turing, the same
argument is waiting. -/
theorem limitDiagonal_not_limitComputable : ¬ LimitComputable limitDiagonal := by
  classical
  rintro ⟨g, hg, hlim⟩
  -- package the guessing program as a single program `e`
  have hF : Computable fun n : ℕ => (g n.unpair.1 (ofNat Code n.unpair.2)).toNat :=
    (Primrec.dom_finite Bool.toNat).to_comp.comp
      (hg.comp (Computable.fst.comp Computable.unpair)
        ((Computable.ofNat Code).comp (Computable.snd.comp Computable.unpair)))
  obtain ⟨e, he⟩ := exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  have hrun : ∀ k, e.eval (Nat.pair k (encode e)) = Part.some (g k e).toNat := by
    intro k
    rw [he]
    simp [Nat.unpair_pair, ofNat_encode]
  have hiff : SettlesOnYes e ↔ SettlesOn (fun k => g k e) true := by
    unfold SettlesOnYes SettlesOn
    refine exists_congr fun k₀ => forall_congr' fun k => forall_congr' fun _ => ?_
    rw [hrun, Part.some_inj]
    cases hgk : g k e <;> simp [hgk]
  have hl := hlim e
  by_cases h : SettlesOnYes e
  · have hd : limitDiagonal e = false := by simp [limitDiagonal, h]
    rw [hd] at hl
    exact Bool.noConfusion ((hiff.1 h).unique hl)
  · have hd : limitDiagonal e = true := by simp [limitDiagonal, h]
    rw [hd] at hl
    exact h (hiff.2 hl)

/-! ## 3. Oracle machines (Turing 1939) -/

/-- The halting problem as an oracle: a black box that answers 1 or 0 to "does program number
`n` halt?" -/
noncomputable def haltingOracle : ℕ →. ℕ := fun n => Part.some (haltsBool (ofNat Code n)).toNat

/-- No Turing machine computes the halting oracle. -/
theorem haltingOracle_not_partrec : ¬ Nat.Partrec haltingOracle := by
  intro h
  have hc : Computable fun n : ℕ => (haltsBool (ofNat Code n)).toNat := Partrec.nat_iff.2 h
  have hb : Computable fun c : Code =>
      decide ((haltsBool (ofNat Code (encode c))).toNat = 1) :=
    Primrec.eq.decide.to_comp.comp (hc.comp Computable.encode) (Computable.const 1)
  refine haltsBool_not_computable (hb.of_eq fun c => ?_)
  rw [ofNat_encode]
  cases haltsBool c <;> simp

/-- **Oracle machines lose nothing**: whatever a Turing machine computes, a machine with any
oracle computes. -/
theorem oracle_machines_extend_turing (O : Set (ℕ →. ℕ)) {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Nat.RecursiveIn O f :=
  hf.recursiveIn

/-- **Oracle machines go strictly beyond Turing.** A machine equipped with the halting oracle
computes a function no Turing machine computes. -/
theorem oracle_machines_beyond_turing :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn {haltingOracle} f ∧ ¬ Nat.Partrec f :=
  ⟨haltingOracle, .oracle _ rfl, haltingOracle_not_partrec⟩

end YesAndBut
