import Frontera

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


def place2 (hn : 2*r ≤ n) (i : Fin 2) (j : Fin r) : Fin n :=
  ⟨i.val*r + j.val,by
    have le := Nat.mul_le_mul_right r i.isLt
    rw [Nat.succ_mul] at le
    omega⟩

def bunch2 (hn : 2*r ≤ n) (i : Fin 2) : Edge n := univ.image (place2 hn i)

lemma bsize2 (h : 2*r ≤ n) (i : Fin 2) : (bunch2 h i).card = r := by
  have inj : Function.Injective (place2 h i) := by
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : i.val*r+x.val = i.val*r+y.val))
  rw [bunch2,card_image_of_injective _ inj]
  simp

lemma bdis2 (h : 2*r ≤ n) {i j : Fin 2} (ne : i ≠ j) :
    Disjoint (bunch2 h i) (bunch2 h j) := by
  have lt {a b : Fin 2} (u : a < b) (x y : Fin r) :
      place2 h a x < place2 h b y := by
    apply Fin.lt_def.mpr
    have v := Nat.mul_le_mul_right r (show a.val + 1 ≤ b.val from u)
    rw [Nat.succ_mul] at v
    dsimp [place2]
    omega
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,he⟩ := mem_image.mp hw
  rcases ne.lt_or_gt with lo | hi
  · exact (lt lo x y).ne he.symm
  · exact (lt hi y x).ne he


/-- Two lists that block every ordered packing of two k-sets
    have combined size at least one full list. -/
theorem two_lists (H : Fin 2 → Family n)
    (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 2*k ≤ n)
    (block : ∀ a : Fin 2 → Edge n, (∀ i, (a i).card = k) →
      (∀ i j, i ≠ j → Disjoint (a i) (a j)) → ∃ i, a i ∈ H i) :
    n.choose k ≤ ∑ i, (H i).card := by
  let B := bunch2 cap
  let p := Fintype.card (Equiv.Perm (Fin n))
  have lower (σ : Equiv.Perm (Fin n)) :
      1 ≤ ∑ i, bit (H i) ((B i).map σ.toEmbedding) := by
    obtain ⟨i,hi⟩ := block (fun i => (B i).map σ.toEmbedding)
      (fun i => (card_map _).trans (bsize2 cap i))
      (fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis2 cap ne))
    have step : bit (H i) ((B i).map σ.toEmbedding) = 1 := if_pos hi
    rw [← step]
    exact single_le_sum (f := fun i => bit (H i) ((B i).map σ.toEmbedding)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have lim : p ≤ ∑ i, visits (H i) (B i) := by
    unfold visits
    rw [sum_comm]
    have h := sum_le_sum (s := univ) (fun σ _ => lower σ)
    simpa [p] using h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  rw [Nat.mul_comm p (n.choose k),mul_sum]
  calc
    _ ≤ n.choose k * ∑ i, visits (H i) (B i) := Nat.mul_le_mul_left _ lim
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => total_visits (H i) (u i) (bsize2 cap i)

end Three
