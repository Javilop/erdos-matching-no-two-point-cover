-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import EMC.Induction
public import EMC.Upstream.Bookkeeping

@[expose] public section

/-! Passing to a shifted subfamily of a prescribed size, and maximality of full stars. -/

open Finset UniformEMC
namespace EMC

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

theorem shifted_trim (hs : Shifted F) {b : ℕ} (hb : b ≤ F.card) :
    ∃ G ⊆ F, Shifted G ∧ G.card = b := by
  induction hf : F.card using Nat.strong_induction_on generalizing F with
  | h m ih =>
    rcases hb.eq_or_lt with e|h
    · exact ⟨F,Subset.rfl,hs,e.symm⟩
    obtain ⟨A,hA,hmax⟩ := exists_max_image F (fun X => ∑ x ∈ X, (x : ℕ))
      (card_pos.mp (by omega))
    have he : Shifted (F.erase A) := by
      intro X hX i j hij hj hi
      have hx := (mem_erase.mp hX).2
      refine mem_erase.mpr ⟨?_, hs X hx i j hij hj hi⟩
      intro ha
      have hl := sum_shiftSet_lt hij hj hi
      rw [shiftSet, if_pos ⟨hj,hi⟩,ha] at hl
      exact (hmax X hx).not_gt hl
    have hc := card_erase_of_mem hA
    obtain ⟨G,hG,hg,cg⟩ := ih _ (by omega : (F.erase A).card < m) he (by omega) rfl
    exact ⟨G,hG.trans (erase_subset _ _),hg,cg⟩

theorem maximal_star (hk : 1 ≤ k) (hn : 3*k ≤ n) (hu : ∀ S ∈ F, S.card = k)
    (h : NoThree F) {u v : Fin n} (huv : u ≠ v) (hs : starU k u v ⊆ F) :
    F = starU k u v := by
  refine Subset.antisymm (fun S hS => mem_starU.mpr ⟨hu S hS, ?_⟩) hs
  by_contra! hmiss
  let W := (univ : Finset (Fin n)) \ (insert u (insert v S))
  have hw : 2*(k-1) ≤ W.card := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_insert_le u (insert v S)
    have := card_insert_le v S
    have := hu S hS
    omega
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (show k-1 ≤ W.card by omega)
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (show k-1 ≤ (W \ A).card by
    rw [card_sdiff_of_subset ha]; omega)
  have hf (X : Finset (Fin n)) (hx : X ⊆ W) : u ∉ X ∧ v ∉ X ∧ Disjoint X S := by
    have hd := (subset_sdiff.mp hx).2
    simpa only [disjoint_insert_right] using hd
  obtain ⟨ua,va,da⟩ := hf A ha
  obtain ⟨ub,vb,db⟩ := hf B (subset_sdiff.mp hb).1
  have hA : insert u A ∈ F := hs (mem_starU.mpr
    ⟨by rw [card_insert_of_notMem ua,ca]; omega, Or.inl (mem_insert_self _ _)⟩)
  have hB : insert v B ∈ F := hs (mem_starU.mpr
    ⟨by rw [card_insert_of_notMem vb,cb]; omega, Or.inr (mem_insert_self _ _)⟩)
  exact h ⟨_,hA,_,hB,_,hS,disjoint_insert_left.mpr
    ⟨by simp [huv,ub],disjoint_insert_right.mpr ⟨va,(subset_sdiff.mp hb).2.symm⟩⟩,
    disjoint_insert_left.mpr ⟨hmiss.1,da⟩,disjoint_insert_left.mpr ⟨hmiss.2,db⟩⟩

theorem shiftMono_ind (hs : Shifted F) (k : ℕ) : ShiftMono k (ind F) := by
  intro i j hij A hA
  have hsA := (mem_powersetCard.mp hA).1
  have hi : i ∉ A := fun h => (mem_sdiff.mp (hsA h)).2 (by simp)
  have hj : j ∉ A := fun h => (mem_sdiff.mp (hsA h)).2 (by simp)
  by_cases h : insert j A ∈ F
  · have ht := hs _ h i j hij (mem_insert_self _ _) (by simp [hi,hij.ne])
    rw [erase_insert hj] at ht
    simp [ind,h,ht]
  · simp [ind,h]
    split <;> norm_num

theorem reduce_to_exact (hk : 2 ≤ k) (hn : 3*k ≤ n) {u v : Fin n} (huv : u ≠ v)
    (exclude : ∀ G : Finset (Finset (Fin n)), Shifted G → (∀ S ∈ G, S.card = k) →
      NoThree G → G.card = n.choose k - (n-2).choose k → (dPart G u v).Nonempty → False) :
    StarBound n k := by
  apply starBound_of_shifted hk hn
  intro A hs hu h hc
  have hA := noThree_of_uniform (by omega) hu h
  obtain ⟨G,hG,hg,cg⟩ := shifted_trim hs hc
  have ug := fun S hS => hu S (hG hS)
  have ng : NoThree G := by
    rintro ⟨X,hX,Y,hY,Z,hZ,a,b,c⟩
    exact hA ⟨X,hG hX,Y,hG hY,Z,hG hZ,a,b,c⟩
  have sub : G ⊆ starU k u v := by
    intro S hS
    refine mem_starU.mpr ⟨ug _ hS,?_⟩
    by_contra! hmiss
    exact exclude G hg ug ng cg ⟨S,mem_dPart.mpr ⟨hS,hmiss⟩⟩
  have eq := eq_of_subset_of_card_le sub (by rw [cg,card_starU k huv])
  rw [eq] at hG
  exact ⟨u,v,huv,maximal_star (by omega) hn hu hA huv hG⟩

end EMC
