import SpineHM
import Point22
import MatchingTwo

open Finset Erdos1020Proof
namespace Three.FK
open Three.Low
variable {n r : ℕ}

theorem bases : Anchors :=
  sufficient (seed7 point22)

/-- The upper bound from the two families A₂, Aᵣ and the Hilton--Milner construction.
    The hypotheses allow matching number at most two. -/
theorem conjecture_three_s_two (hr : 2 ≤ r) (hn : 3*r ≤ n)
    (F : Finset (Finset (Fin n))) (uniform : ∀ A ∈ F, A.card = r)
    (free : ¬ F.HasHypergraphMatching 3)
    (cover : ∀ C : Finset (Fin n), C.card ≤ 2 → ∃ A ∈ F, Disjoint A C) :
    F.card ≤ max ((3*r-1).choose r)
      (max (n.choose r - ((n-5).choose r + 5 * (n-5).choose (r-1)))
        (n.choose r - (n-2).choose r + 1 - (n-r-2).choose (r-1))) := by
  rw [show n-r-2=n-(r+2) by omega]
  exact conjecture_bound bases hr hn F ⟨uniform,free⟩ ((cover_iff F).mpr cover)

/-- Exact maximum under the same restriction. This includes all six strict A₂ cases. -/
theorem maximum_restricted (hr : 2 ≤ r) (hn : 3*r ≤ n) :
    restricted n r = if n=3*r then (n-1).choose r else if n < start r then
      n.choose r - ((n-5).choose r + 5 * (n-5).choose (r-1))
      else n.choose r - (n-2).choose r + 1 - (n-r-2).choose (r-1) :=
  sharp bases hr hn

/-- Literal maximum with matching number exactly two, as in the original conjecture. -/
theorem maximum_exact (hr : 2 ≤ r) (hn : 3*r ≤ n) :
    Hypergraph.extremalNumber n r (fun F => F.HasHypergraphMatching 2 ∧
       ¬ F.HasHypergraphMatching 3 ∧ ∀ C : Finset (Fin n), C.card ≤ 2 → ∃ A ∈ F, Disjoint A C) =
      if n=3*r then (n-1).choose r else if n < start r then
        n.choose r - ((n-5).choose r + 5 * (n-5).choose (r-1))
      else n.choose r - (n-2).choose r + 1 - (n-r-2).choose (r-1) := by
  rw [← maximum_restricted hr hn, restricted_of_value (value bases hr hn)]
  exact exact_of_value hr hn (value bases hr hn)

theorem extremizers (hr : 4 ≤ r) (hn : start r ≤ n) (F : Family n) :
    (Legal F r ∧ LargeCover F ∧ F.card = restricted n r) ↔ Mixed F r :=
  representation bases hr hn F

theorem labelled (hr : 4 ≤ r) (hn : start r ≤ n) :
    (peak n r).card = n*((n-1)*(n-2).choose r) :=
  count bases hr hn

theorem boundary (hr : 2 ≤ r) (hn : 3*r=n) (F : Family n) (L : Legal F r) :
    F.card = restricted n r ↔ ∃ U : Finset (Fin n), U.card=n-1 ∧ F=U.powersetCard r := by
  rw [maximum_restricted hr hn.le,if_pos hn.symm]
  exact boundary_models (by omega) hn F L

theorem example16 : restricted 16 5 = 2256 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

theorem example17 : restricted 17 5 = 2976 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

theorem example22 : restricted 22 7 = 91309 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

theorem example25 : restricted 25 8 = 584827 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

theorem example28 : restricted 28 9 = 3758041 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

theorem example31 : restricted 31 10 = 24229778 := by
  rw [maximum_restricted (by decide) (by decide)]
  decide +kernel

#print axioms bases
#print axioms conjecture_three_s_two
#print axioms maximum_restricted
#print axioms maximum_exact
#print axioms extremizers
#print axioms labelled
#print axioms boundary
#print axioms example16
#print axioms example17
#print axioms example22
#print axioms example25
#print axioms example28
#print axioms example31
end Three.FK
