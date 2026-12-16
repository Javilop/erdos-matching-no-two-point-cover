module

public import EMC.Trim
public import EMC.HMSize
public import EMC.Complement
public import EMC.SwapBounds
public import EMC.Marked
public import EMC.Spectral
public import EMC.Moments
public import EMC.Square

@[expose] public section


/- This module uses the spectral, swap and moment assembly of
   EMC/Critical.lean by wispiANt, commit 028de0c, Apache-2.0.
   Modified for an exact, positive integer deficit on 16 December 2026.
   The marked coordinates are estimated before trimming. -/
open Finset UniformEMC
namespace EMC.HM

theorem two_N {n k : ℕ} (hn : n=3*k+1) (hk : 10 ≤ k) :
    2 * N k ≤ n.choose k := by
  let m := 3*k-1
  have h₁ (x : ℕ) : (x+1).choose k = x.choose (k-1) + x.choose k := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.choose_succ_succ' x (k-1)
  have he : N k = 2*m.choose (k-1) := N_half (by omega)
  have hh : N k = m.choose k := rfl
  have h₂ : m.choose (k-1) ≤ (m+1).choose (k-1) := Nat.choose_le_choose _ (by omega)
  rw [show n=m+1+1 by unfold m;omega, h₁ (m+1), h₁ m]
  omega

theorem trim_room {n k : ℕ} (hn : n=3*k+1) (hk : 10 ≤ k) :
    (n-2).choose k + cut k ≤ n.choose k := by
  have h : cut k ≤ N k := by
    have hu : Cert.ε k ≤ 1 := (eps_small hk).trans (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (N k))
    rw [eps_mul hk, one_mul] at h₁
    exact_mod_cast h₁
  rw [show n-2=3*k-1 by omega]
  change N k + cut k ≤ _
  have := two_N hn hk
  omega

/-- At the near-optimal density, large outside mass is impossible. -/
theorem exclude_many {n k : ℕ} (hn : n = 3*k+1) (h10 : 10 ≤ k)
    {i j : Fin n} (hi : i.val = 0) (hj : j.val = 1)
    (J : Finset (Finset (Fin n))) (hsJ : Shifted J) (huJ : ∀ X ∈ J, X.card = k)
    (hJ : NoThree J) (hcJ : n.choose k ≤ J.card + (n-2).choose k + D k)
    (hbig : 2*D k ≤ (dPart J i j).card) : False := by
  have hk : 3 ≤ k := by omega
  have hc : n.choose k ≤ J.card + (n-2).choose k + cut k := by
    have := D_le_cut h10
    omega
  have hroom := trim_room hn h10
  have hiJ : (dPart J i j).Nonempty := card_pos.mp (by have := D_pos (k:=k) (by omega);omega)
  obtain ⟨F,hF,hs,hsize⟩ := shifted_trim hsJ
    (show n.choose k - ((n-2).choose k + cut k) ≤ J.card by omega)
  have hc' : (F.card : ℝ) = n.choose k - (1+Cert.ε k)*(n-2).choose k := by
    rw [hsize,Nat.cast_sub hroom, Nat.cast_add]
    have he : Cert.ε k * (↑((n-2).choose k) : ℝ) = cut k := by
      rw [show n-2=3*k-1 by omega]
      exact eps_mul h10
    rw [add_mul, one_mul, he]
  have hu : ∀ X ∈ F, X.card = k := fun X hX => huJ X (hF hX)
  have h : NoThree F := by
    rintro ⟨X,hX,Y,hY,Z,hZ,hxyz⟩
    exact hJ ⟨X,hF hX,Y,hF hY,Z,hF hZ,hxyz⟩
  have hN : Fintype.card (Fin n) = 3*k+1 := (Fintype.card_fin n).trans hn
  have hl : k < Fintype.card (Fin n) := by omega
  have hk' : 0 < k := by omega
  let A := layer k (univ : Finset (Fin n))
  let G := ind F
  let L := lin (coeff k G)
  let m := avg A (Y k G)
  let w := Cert.κ k * ∑ r, coeff k G r ^ 2
  have hA : A.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have ha : avg A G = Cert.a k :=
    avg_ind_critical hk' hN (fun X hX => mem_powersetCard.mpr ⟨subset_univ _,hu X hX⟩)
      (by rw [Fintype.card_fin]; exact hc')
  have hb : ∀ X ∈ A, G X = 0 ∨ G X = 1 := by
    intro X _
    by_cases hx : X ∈ F <;> simp [G,ind,hx]
  have hM := shiftMono_ind hs k
  have hanti := coeff_antitone hk' hl hM
  have hzero := sum_coeff k G
  have hw : avg A (fun X => L X ^ 2) = w := avg_lin_sq_critical hk hN hzero
  obtain ⟨hwl,hwh,hU,hGL,hUL,hU2,hproj⟩ := spectral_bounds hk hN G ha hb m w rfl hw
  obtain ⟨hml,hmh,hweight⟩ := swap_bounds hk' hN h hM ha i (fun _ => by omega)
  have ht : (D k:ℝ)/(n-2).choose k ≤ Cert.ε k := by
    rw [show n-2 = 3*k-1 by omega]
    exact ratio h10
  have hpair := marked_pair hn hk huJ hJ hsJ hF ha hcJ ht (eps_small h10) hi hj hiJ hbig
  have hYL := avg_Y_mul_lin_ge hk' hl hM (Z := Y k G) (d := Cert.d k)
    (fun _ _ hij => delta_Y_ge hk' hN h hM hij)
  rw [hw] at hYL
  exact square_contradiction (i := i) (j := j) (coeff := coeff k G)
    h10 hA hb (Y_nonneg hk' hN h) ha hU (avg_lin hl.le hzero) hw hGL hUL rfl
    hYL hproj hU2 rfl (lin_cube_critical hk hN hzero) (lin_fourth_critical hk hN hzero)
    (hanti (by omega)) (fun r hr => hanti (by omega)) hpair hweight hml hmh hwl hwh


#print axioms exclude_many
end EMC.HM
