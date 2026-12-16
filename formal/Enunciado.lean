import Maximo

/-!
The three definitions collected here are copied from Google DeepMind,
Formal Conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. License Apache 2.0
(see LICENCIA-Formal-Conjectures.txt). This local excerpt contains
only the definitions from the two files below. The proofs are new.
No proof of the open general conjecture is imported.
-/

-- FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean
namespace Finset
variable {V : Type*} [DecidableEq V]
def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint
end Finset

namespace Hypergraph
open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card
end Hypergraph

-- FormalConjectures/ErdosProblems/1020.lean
namespace Erdos1020
noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k
end Erdos1020

namespace Three
open Finset

lemma use_sup {n r b : ℕ} (h : Sharp n r b) (P : Family n → Prop)
    (equiv : ∀ H, P H ↔ ¬ HasMatching H 3) :
    Hypergraph.extremalNumber n r P = b := by
  classical
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨sub,free⟩ := mem_filter.mp hF
    exact h.1 F (fun a ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2) ((equiv F).mp free)
  · obtain ⟨F,u,free,sz⟩ := h.2
    rw [← sz]
    apply Finset.le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,u a ha⟩),(equiv F).mpr free⟩

lemma as_in_FC {n r b : ℕ} (h : Sharp n r b) : Erdos1020.f n r 3 = b :=
  use_sup h _ (fun _ => Iff.rfl)

lemma erdos_forms {r n : ℕ} (hr : 0 < r) (hn : r*3-1 ≤ n) (h : Sharp n r (erdos n r)) :
    Erdos1020.f n r 3 = max ((r*3-1).choose r) (n.choose r - (n-3+1).choose r) := by
  rw [as_in_FC h]
  unfold erdos
  split
  · next lt =>
    have en : r*3-1 = n := by omega
    rw [en,max_eq_left (Nat.sub_le _ _)]
  · rw [Nat.mul_comm 3 r,show n-3+1 = n-2 by omega]


end Three
