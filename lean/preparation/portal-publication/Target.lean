import Mathlib

/-- The least natural number missing from a finite set of natural numbers. -/
def PNimHeavyInterval.mex (s : Finset Nat) : Nat :=
  (Finset.range (s.card + 1) \ s).min' (by
    apply Finset.sdiff_nonempty.mpr
    intro h
    have hc := Finset.card_le_card h
    simp only [Finset.card_range] at hc
    omega)

/-- A partition is represented by its nonincreasing positive row lengths. -/
abbrev PNimHeavyInterval.Position := List Nat

/-- Delete the indicated zero-based diagram columns and merge what remains. -/
def PNimHeavyInterval.deleteColumns (p deleted : PNimHeavyInterval.Position) :
    PNimHeavyInterval.Position :=
  (p.map fun n => n - (deleted.filter fun j => j < n).length).filter (· != 0)

/-- Delete a nonempty subset of rows. -/
def PNimHeavyInterval.rowMoves (p : PNimHeavyInterval.Position) : List PNimHeavyInterval.Position :=
  p.sublists.filter (fun q => q.length < p.length)

/-- Delete a nonempty subset of the columns present in the first row. -/
def PNimHeavyInterval.columnMoves (p : PNimHeavyInterval.Position) :
    List PNimHeavyInterval.Position :=
  ((List.range (p.headD 0)).sublists.filter (· != [])).map (PNimHeavyInterval.deleteColumns p)

/-- All 1-PNim followers. The sum filter is redundant on positive partitions. -/
def PNimHeavyInterval.moves (p : PNimHeavyInterval.Position) : List PNimHeavyInterval.Position :=
  (PNimHeavyInterval.rowMoves p ++ PNimHeavyInterval.columnMoves p).filter (fun q => q.sum < p.sum)

/-- The 1-PNim Grundy function, recursively evaluated by cell count. -/
def PNimHeavyInterval.grundy : PNimHeavyInterval.Position → Nat :=
  (measure List.sum).wf.fix fun p rec =>
    PNimHeavyInterval.mex ((PNimHeavyInterval.moves p).attach.map (fun q => rec q.val (by
      have hq := q.property
      simp only [PNimHeavyInterval.moves, List.mem_filter] at hq
      have hdecreases : q.val.sum < p.sum := of_decide_eq_true hq.2
      exact hdecreases))).toFinset

/-- Nonincreasing positive lists, including the empty partition. -/
def PNimHeavyInterval.IsPartition (p : PNimHeavyInterval.Position) : Prop :=
  p.Pairwise (· ≥ ·) ∧ p.all (· > 0) = true

/-- Young's-lattice order, expressed by length and aligned row comparisons. -/
def PNimHeavyInterval.youngLE (p q : PNimHeavyInterval.Position) : Prop :=
  p.length ≤ q.length ∧ (p.zip q).all (fun pair => pair.1 ≤ pair.2) = true

def PNimHeavyInterval.rectangle (a b : Nat) : PNimHeavyInterval.Position :=
  List.replicate (b + 1) (a + 1)

def PNimHeavyInterval.staircase (a b : Nat) : PNimHeavyInterval.Position :=
  (List.range (b + 1)).map (fun i => a + 1 - i)

/-- A nonempty partition is heavy when Grundy value equals longest-play length. -/
def PNimHeavyInterval.heavy (p : PNimHeavyInterval.Position) : Prop :=
  p ≠ [] ∧ PNimHeavyInterval.grundy p = p.headD 0 + p.length - 1

/-- Gottlieb-Krnc-Mursic Conjecture 2, with every partition quantifier explicit. -/
def wishpool_target_prop : Prop :=
  ∀ a b : Nat, b ≤ a → PNimHeavyInterval.heavy (PNimHeavyInterval.rectangle a b) →
    ∀ p : PNimHeavyInterval.Position, PNimHeavyInterval.IsPartition p →
      PNimHeavyInterval.youngLE (PNimHeavyInterval.staircase a b) p →
      PNimHeavyInterval.youngLE p (PNimHeavyInterval.rectangle a b) → PNimHeavyInterval.heavy p
