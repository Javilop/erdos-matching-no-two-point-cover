module

public import EMC.HMSize

@[expose] public section

/-! A dyadic majorant for the mixed incidence kernel. -/
namespace EMC.HM
variable {k : ℕ}

lemma ratio₁ (hk : 10 ≤ k) :
    (2*k-2).choose (k-1) * (2*k-1) = D k * k := by
  have h := Nat.choose_mul_succ_eq (2*k-2) (k-1)
  rwa [show 2*k-2+1=2*k-1 by omega,show 2*k-1-(k-1)=k by omega] at h

lemma ratio₂ (hk : 10 ≤ k) :
    (2*k-3).choose (k-1) * (2*(2*k-1)) = D k * k := by
  have h := Nat.choose_mul_succ_eq (2*k-3) (k-1)
  rw [show 2*k-3+1=2*k-2 by omega,show 2*k-2-(k-1)=k-1 by omega,
      show 2*k-2=2*(k-1) by omega, ← mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_right (show 0<k-1 by omega) h
  rw [← mul_assoc,he,← show 2*k-2=2*(k-1) by omega,ratio₁ hk]

lemma ratio₃ (hk : 10 ≤ k) :
    (2*k-4).choose (k-1) * (2*(2*k-1)*(2*k-3)) = D k * k * (k-2) := by
  have h := Nat.choose_mul_succ_eq (2*k-4) (k-1)
  rw [show 2*k-4+1=2*k-3 by omega,show 2*k-3-(k-1)=k-2 by omega] at h
  rw [mul_comm (2*(2*k-1)),← mul_assoc,h,← ratio₂ hk]
  ring

lemma bound₁ (hk : 10 ≤ k) : 32 * (2*k-2).choose (k-1) ≤ 20 * D k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*k-1 by omega)
  rw [mul_assoc, ratio₁ hk, mul_left_comm, mul_assoc]
  nlinarith only [Nat.mul_le_mul_left (D k) (show 32*k ≤ 20*(2*k-1) by omega)]

lemma bound₂ (hk : 10 ≤ k) : 32 * (2*k-3).choose (k-1) ≤ 9 * D k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*(2*k-1) by omega)
  rw [mul_assoc, ratio₂ hk]
  nlinarith only [Nat.mul_le_mul_left (D k) (show 32*k ≤ 9*(2*(2*k-1)) by omega)]

lemma bound₃ (hk : 10 ≤ k) : 32 * (2*k-4).choose (k-1) ≤ 4 * D k := by
  apply Nat.le_of_mul_le_mul_right _
    (show 0<2*(2*k-1)*(2*k-3) from Nat.mul_pos (by omega) (by omega))
  rw [mul_assoc,ratio₃ hk]
  have hx : 32*k*(k-2) ≤ 4*(2*(2*k-1)*(2*k-3)) := by
    obtain ⟨l,rfl⟩ : ∃ l, k=l+2 := ⟨k-2, by omega⟩
    rw [show 2*(l+2)-1=2*l+3 by omega, show 2*(l+2)-3=2*l+1 by omega,Nat.add_sub_cancel]
    nlinarith
  nlinarith only [Nat.mul_le_mul_left (D k) hx]

lemma kernel_bound (hk : 10 ≤ k) (d : ℕ) :
    32 * (2*k-1-d).choose (k-1) ≤
    (4 + (if d=0 then 28 else 0) + (if d=1 then 16 else 0) +
      (if d=2 then 5 else 0)) * D k := by
  by_cases a : d=0
  · subst d
    norm_num [D]
  by_cases b : d=1
  · subst d
    rw [show 2*k-1-1=2*k-2 by omega]
    simpa using bound₁ hk
  by_cases c : d=2
  · subst d
    rw [show 2*k-1-2=2*k-3 by omega]
    simpa using bound₂ hk
  simp only [if_neg a,if_neg b,if_neg c,add_zero]
  exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (show 2*k-1-d ≤ 2*k-4 by omega))).trans (bound₃ hk)

lemma row_coeff (hk : 10 ≤ k) :
    28 + 16*(k*(2*k-1)) + 5*(k.choose 2 * (2*k-1).choose 2) ≤ 5*k^4 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<4 by decide)
  have he : 4*(k.choose 2*(2*k-1).choose 2) = k*(k-1)*((2*k-1)*(2*k-2)) := by
    rw [show 2*k-2=2*k-1-1 by omega,← twice_choose,← twice_choose]
    ring
  have hx : 4*(28 + 16*(k*(2*k-1))) + 5*(k*(k-1)*((2*k-1)*(2*k-2))) ≤ 4*(5*k^4) := by
    obtain ⟨l,rfl⟩ : ∃ l, k=l+10 := ⟨k-10,by omega⟩
    rw [show 2*(l+10)-1=2*l+19 by omega, show 2*(l+10)-2=2*l+18 by omega,show l+10-1=l+9 by omega]
    nlinarith [Nat.zero_le (l^2),Nat.zero_le (l^3)]
  linarith only [hx,he]

lemma D_power (hk : 10 ≤ k) : 10*k^5 ≤ 11*D k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have hp : (k+1)^5 ≤ 3*k^5 := by
      obtain ⟨l,rfl⟩ : ∃ l, k=l+10 := ⟨k-10,by omega⟩
      nlinarith [Nat.zero_le (l^5), Nat.zero_le (l^4), Nat.zero_le (l^3), Nat.zero_le (l^2)]
    linarith only [hp,ih,(D_mono (k:=k) (by omega)).1]

lemma row_coeff_bound (hk : 10 ≤ k) : (2*k-1)*(5*k^4) ≤ 11*D k := by
  calc
    _ ≤ 2*k*(5*k^4) := Nat.mul_le_mul_right _ (by omega)
    _ = 10*k^5 := by ring
    _ ≤ _ := D_power hk
end EMC.HM
