import FamiliasLargas
import Unicidad
open Finset Erdos1020Proof
namespace Three
variable {n r : ℕ} {F : Family n}

/-- Families on the labelled vertex set attaining the restricted value. -/
noncomputable def peak (n r : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter fun F => Legal F r ∧ LargeCover F ∧ F.card = hmBound n r

theorem peakmem : F ∈ peak n r ↔ Legal F r ∧ LargeCover F ∧ F.card = hmBound n r := by
  classical
  simp [peak]

theorem census_peak (hr : 3 ≤ r) (hn : 3*r+1 ≤ n)
    (eq : ∀ F : Family n, (Legal F r ∧ LargeCover F ∧ F.card = hmBound n r) ↔ Mixed F r) :
    (peak n r).card = n*((n-1)*(n-2).choose r) := by
  classical
  let U := (univ : Edge n).powersetCard 1
  have E : peak n r = U.biUnion (fun L => longOver L r) := by
    ext A
    rw [peakmem,eq,mem_biUnion]
    constructor
    · rintro ⟨L,c,D,h,g⟩
      exact ⟨L,mem_powersetCard.mpr ⟨subset_univ _,h.one⟩,
        (long_over_mem h.one hr).mpr ⟨c,D,h,h.size,g⟩⟩
    · rintro ⟨L,hL,m⟩
      obtain ⟨c,D,h,_,g⟩ := (long_over_mem (mem_powersetCard.mp hL).2 hr).mp m
      exact ⟨L,c,D,h,g⟩
  have du : (U : Set (Edge n)).PairwiseDisjoint (fun L => longOver L r) := by
    intro L l M m ne
    apply disjoint_left.mpr
    intro A a b
    obtain ⟨c,D,h,_,g⟩ := (long_over_mem (mem_powersetCard.mp l).2 hr).mp a
    obtain ⟨d,D',h',_,g'⟩ := (long_over_mem (mem_powersetCard.mp m).2 hr).mp b
    exact ne (h.same_centres h' hn (g.symm.trans g'))
  rw [E,card_biUnion du]
  calc
    _ = ∑ _ ∈ U, (n-1)*(n-2).choose r :=
      sum_congr rfl fun _ m => long_total (mem_powersetCard.mp m).2 hr hn
    _ = _ := by simp [U,card_powersetCard]
#print axioms census_peak
end Three
