import EMC.Basic
import EMC.Upstream.Bookkeeping
import Extension

open Finset Erdos1020Proof
namespace Three
variable {n r : ℕ} {F : Family n} {i j : Fin n}

lemma outside_lower (hi : i.val=0) (hj : j.val=1) (h : Far F r) (G : Game F r)
    (hn : r+2 ≤ n) : 2 ≤ (UniformEMC.dPart F i j).card := by
  obtain ⟨A,hA,x,hx,hxv⟩ := h
  obtain ⟨hm,hout⟩ := mem_filter.mp hA
  have hai : i ∉ A := fun h => by have := (empty_prefix _ _).mp hout i h;omega
  have haj : j ∉ A := fun h => by have := (empty_prefix _ _).mp hout j h;omega
  have nec : ¬ (segment n (r+2)) ⊆ insert i (insert j (A.erase x)) := by
    intro inc
    have hc := card_le_card inc
    rw [segment_count hn] at hc
    have h₁ := card_insert_le i (insert j (A.erase x))
    have h₂ := card_insert_le j (A.erase x)
    rw [card_erase_of_mem hx, G.uniform _ hm] at h₂
    have := G.pos
    omega
  obtain ⟨y,hy,hy'⟩ := not_subset.mp nec
  have hl : y < x := show y.val < x.val from lt_of_lt_of_le (segment_mem.mp hy) hxv
  simp only [mem_insert, mem_erase, not_or] at hy'
  have hyA : y ∉ A := fun h => hy'.2.2 ⟨hl.ne,h⟩
  let B := insert y (A.erase x)
  have he : B ∈ F := G.sh y x hl A hm hx hyA
  have hnB : i ∉ B ∧ j ∉ B := by
    simp [B,Ne.symm hy'.1,Ne.symm hy'.2.1,hai,haj]
  have hne : A ≠ B := by
    intro eq
    exact hyA (eq.symm ▸ (show y ∈ B from mem_insert_self ..))
  exact Finset.one_lt_card.mpr
    ⟨A, UniformEMC.mem_dPart.mpr ⟨hm,hai,haj⟩,B,UniformEMC.mem_dPart.mpr ⟨he,hnB⟩,hne⟩

def SpectralThreshold : Prop :=
  ∀ {n k : ℕ} {i j : Fin n} {J : Finset (Finset (Fin n))},
    n=3*k+1 → 10 ≤ k → i.val=0 → j.val=1 → UniformEMC.Shifted J →
    (∀ X ∈ J, X.card=k) → EMC.NoThree J → 2 ≤ (UniformEMC.dPart J i j).card →
    J.card + (2*k-1).choose (k-1) ≤ n.choose k - (n-2).choose k

theorem transport (spectral : SpectralThreshold) : DiagonalAfterNine := by
  intro r hr F G far
  let i : Fin (3*r+1) := ⟨0,by omega⟩
  let j : Fin (3*r+1) := ⟨1,by omega⟩
  have hu : UniformEMC.Shifted F := fun X hX a b hab => G.sh a b hab X hX
  have ht : EMC.NoThree F := by
    rintro ⟨A,hA,B,hB,C,hC,ab,ac,bc⟩
    exact no_three_members (r:=r) ⟨G.uniform,G.free⟩ G.pos hA hB hC ab ac bc
  have h₂ := outside_lower (i:=i) (j:=j) rfl rfl far G (by omega)
  rw [show 3*r+1-(r+2)=2*r-1 by omega]
  exact spectral (i:=i) (j:=j) rfl hr rfl rfl hu G.uniform ht h₂
#print axioms transport
end Three
