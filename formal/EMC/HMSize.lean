module

public import EMC.Basic
public import EMC.CertificateDefs

@[expose] public section

/-! Integer trimming at a quadratic fraction of a layer. -/
namespace EMC.HM
def D (k : ℕ) := (2*k-1).choose (k-1)
def N (k : ℕ) := (3*k-1).choose k
def P (k : ℕ) := (3*k-1)*(3*k-2)
def cut (k : ℕ) := 2 * (N k - 9 * (3*k-3).choose (k-2))
variable {k : ℕ}

lemma D_pos (hk : 1 ≤ k) : 0 < D k :=
  Nat.choose_pos (by omega)
lemma N_pos (hk : 1 ≤ k) : 0 < N k :=
  Nat.choose_pos (by omega)
lemma P_pos (hk : 1 ≤ k) : 0 < P k :=
  Nat.mul_pos (by omega) (by omega)

lemma twice_choose (n : ℕ) : 2 * n.choose 2 = n*(n-1) := by
  have h := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at h
  exact (Nat.mul_comm ..).trans h

lemma D_step (hk : 1 ≤ k) : D (k+1)*(k+1) = D k*(4*k+2) := by
  have h : (2*k).choose k = 2 * D k := by
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
    rw [show 2*(l+1)=2*l+1+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
    unfold D
    rw [show 2*(l+1)-1=2*l+1 by omega,Nat.add_sub_cancel]
    omega
  unfold D at *
  rw [show 2*(k+1)-1=2*k+1 by omega, Nat.add_sub_cancel]
  have h₂ := Nat.add_one_mul_choose_eq (2*k) k
  have h₃ := Nat.choose_succ_right_eq (2*k+1) k
  rw [show 2*k+1-k=k+1 by omega] at h₃
  rw [← h₃, ← h₂, h]
  ring

lemma D_mono (hk : 1 ≤ k) : 3*D k ≤ D (k+1) ∧ D (k+1) ≤ 4*D k := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0<k+1 by omega)
    rw [D_step hk]
    nlinarith [Nat.zero_le (D k)]
  · apply Nat.le_of_mul_le_mul_right _ (show 0<k+1 by omega)
    rw [D_step hk]
    nlinarith [Nat.zero_le (D k)]

lemma N_half (hk : 1 ≤ k) : N k = 2*(3*k-1).choose (k-1) := by
  have h := Nat.choose_succ_right_eq (3*k-1) (k-1)
  rw [Nat.sub_add_cancel hk, show 3*k-1-(k-1)=2*k by omega] at h
  apply Nat.eq_of_mul_eq_mul_right hk
  unfold N
  rw [h]
  ring

lemma N_mono (hk : 2 ≤ k) : 5*N k ≤ N (k+1) := by
  let m := 3*k-1
  have h : m.choose k ≤ m.choose (k+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<k+1 by omega)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (show k+1 ≤ m-k by unfold m; omega)
  have he : m.choose k = 2*m.choose (k-1) := N_half (by omega)
  have h₁ (x : ℕ) : (x+1).choose k = x.choose (k-1) + x.choose k := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.choose_succ_succ' x (k-1)
  have h₂ : m.choose (k-1) ≤ (m+1).choose (k-1) := Nat.choose_le_choose _ (by omega)
  unfold N
  rw [show 3*(k+1)-1=m+1+1+1 by unfold m;omega, Nat.choose_succ_succ',
    Nat.choose_succ_succ',Nat.choose_succ_succ', h₁ (m+1), h₁ m]
  change 5*m.choose k ≤ _
  omega

lemma P_mono (hk : 10 ≤ k) : 4*P (k+1) ≤ 5*P k := by
  obtain ⟨l,rfl⟩ : ∃ l, k=l+10 := ⟨k-10, by omega⟩
  unfold P
  rw [show 3*(l+10+1)-1=3*l+32 by omega, show 3*(l+10+1)-2=3*l+31 by omega,
    show 3*(l+10)-1=3*l+29 by omega,show 3*(l+10)-2=3*l+28 by omega]
  nlinarith

lemma D_upper (hk : 10 ≤ k) : P k * D k ≤ 4*N k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    calc
      _ ≤ P (k+1)*(4*D k) := Nat.mul_le_mul_left _ (D_mono (by omega)).2
      _ = 4*P (k+1)*D k := by ring
      _ ≤ 5*P k*D k := Nat.mul_le_mul_right _ (P_mono hk)
      _ = 5*(P k*D k) := by ring
      _ ≤ 5*(4*N k) := Nat.mul_le_mul_left _ ih
      _ = 4*(5*N k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (N_mono (by omega))

lemma cut_eq (hk : 2 ≤ k) : P k * cut k = 4 * N k := by
  let C := (3*k-3).choose (k-2)
  have h₁ : P k*C = N k * (k*(k-1)) := by
    have h := Nat.choose_mul (n:=3*k-1) (k:=k) (s:=2) hk
    rw [show 3*k-1-2=3*k-3 by omega] at h
    unfold C N P
    rw [show 3*k-2=3*k-1-1 by omega, ← twice_choose, ← twice_choose]
    rw [mul_assoc, ← h]
    ring
  have h₂ : P k = 2 + 9 * (k*(k-1)) := by
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
    unfold P
    rw [show 3*(l+1)-1=3*l+2 by omega,show 3*(l+1)-2=3*l+1 by omega, Nat.add_sub_cancel]
    ring
  change P k * (2*(N k-9*C)) = _
  rw [mul_left_comm, Nat.mul_sub, mul_left_comm (P k) 9, h₁,h₂]
  have h₃ : (2+9*(k*(k-1)))*N k = 2*N k + 9*(N k * (k*(k-1))) := by ring
  rw [h₃, Nat.add_sub_cancel]
  ring

lemma D_le_cut (hk : 10 ≤ k) : D k ≤ cut k :=
  Nat.le_of_mul_le_mul_left ((D_upper hk).trans_eq (cut_eq (by omega)).symm) (P_pos (by omega))

lemma eps_small (hk : 10 ≤ k) : Cert.ε k ≤ 1/200 := by
  have h : (10:ℝ) ≤ k := by exact_mod_cast hk
  unfold Cert.ε
  apply (div_le_iff₀ (by nlinarith)).mpr
  nlinarith

lemma eps_mul (hk : 10 ≤ k) : Cert.ε k * N k = cut k := by
  have h : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (P k:ℝ) = (3*(k:ℝ)-1)*(3*(k:ℝ)-2) := by
    unfold P
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rfl
  have he : (P k : ℝ) * cut k = 4*(N k:ℝ) := by exact_mod_cast cut_eq (k:=k) (by omega)
  unfold Cert.ε
  rw [← hp, div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast (P_pos (k:=k) (by omega)).ne')]
  linarith

lemma ratio (hk : 10 ≤ k) : (D k:ℝ)/N k ≤ Cert.ε k := by
  rw [div_le_iff₀ (by exact_mod_cast N_pos (k:=k) (by omega)),eps_mul hk]
  exact_mod_cast D_le_cut hk

end EMC.HM
