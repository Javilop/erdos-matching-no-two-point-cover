module

public import EMC.SwapAvg
public import EMC.CertificateDefs

@[expose] public section

/-! A pointwise sum of squares, followed by its exact expansion as a
linear combination of the joint moments. -/

namespace EMC.Square
open Cert Finset
noncomputable section

variable {k : ℝ}

private lemma circle (z : ℝ) :
    (-2*z/(1+z^2))^2 + ((1-z^2)/(1+z^2))^2 = 1 := by
  have : 0 < 1 + z^2 := by positivity
  field_simp
  ring

private lemma shift (sg : Signs k) :
    σ k * h k = C k - (1-q k)*(u k-b k*(τ k)^2) - q k*D k :=
  mul_div_cancel₀ _ sg.σ_pos.ne'

private lemma cancel (sg : Signs k) : (j k)^2 = 2*b k*(D k+d k) := by
  unfold D
  rw [sub_add_cancel, mul_div_cancel₀ _ (mul_pos (by norm_num) sg.b_pos).ne']

private lemma square_id (sg : Signs k) (G U S P J : ℝ)
    (hP : P = b k*S^2 + ℓ k*S + u k) (hJ : J = j k*S + h k) :
    (U+P)^2+G*((D k)^2+J^2-2*D k*P)-2*(G*U)*(C k+R k*S) =
      (1-G)*(U+P)^2 + G*((P-D k+q k*U)^2+(J-σ k*U)^2) +
      2*(1-q k)*b k*(G*U)*(S-τ k)^2 := by
  have he : (1-q k)*(P-b k*(S-τ k)^2) + q k*D k + σ k*J = C k + R k*S := by
    rw [hP, hJ, R, mul_add (σ k), shift sg]
    ring
  have hc : (q k)^2 + (σ k)^2 = 1 := circle (x k)
  linear_combination 2*G*U*he - G*U^2*hc

private lemma raw_nonneg (sg : Signs k) {G U : ℝ} (hG : G = 0 ∨ G = 1)
    (hY : 0 ≤ G * U) (S : ℝ) :
    0 ≤ (U+(b k*S^2 + ℓ k*S + u k))^2 +
      G*((D k)^2+(j k*S+h k)^2-2*D k*(b k*S^2 + ℓ k*S + u k)) -
      2*(G*U)*(C k+R k*S) := by
  rw [square_id sg G U S _ _ rfl rfl]
  have h₀ : 0 ≤ G := by rcases hG with rfl | rfl <;> norm_num
  have h₁ : 0 ≤ 1 - G := by rcases hG with rfl | rfl <;> norm_num
  have hq := sub_pos.mpr sg.q_lt
  have hb := sg.b_pos
  positivity

/-- A linear form in all the moments involved in the test. The last
variable is the expectation of (U+dG)L², where the degree-two part cancels. -/
def terms (k U₂ U G L L₂ L₃ L₄ UL GL₁ GU GUL Z : ℝ) :=
  U₂ + 2*u k*U + (u k)^2 + ((D k)^2+(h k)^2-2*D k*u k)*G
    + (-2*C k)*GU + (-6*R k)*GUL + 6*u k*ℓ k*L + (9*(ℓ k)^2+18*b k*u k)*L₂
    + 6*ℓ k*UL + (6*j k*h k-6*D k*ℓ k)*GL₁
    + 18*b k*Z + 54*b k*ℓ k*L₃ + 81*(b k)^2*L₄

set_option maxHeartbeats 500000 in
private lemma terms_nonneg (sg : Signs k) {G U : ℝ} (hG : G = 0 ∨ G = 1)
    (hY : 0 ≤ G * U) (L : ℝ) :
    0 ≤ terms k (U^2) U G L (L^2) (L^3) (L^4) (U*L) (G*L) (G*U) (G*U*L)
      ((U+d k*G)*L^2) := by
  convert raw_nonneg sg hG hY (3*L) using 1
  unfold terms
  linear_combination -9*G*L^2*(cancel sg)

variable {α : Type*} {A : Finset α}

lemma expectation (sg : Signs k) (hA : A.Nonempty) {G U L : α → ℝ}
    (hG : ∀ x ∈ A, G x = 0 ∨ G x = 1) (hY : ∀ x ∈ A, 0 ≤ G x * U x) :
    0 ≤ terms k (avg A fun x => U x^2) (avg A U) (avg A G) (avg A L)
        (avg A fun x => L x^2) (avg A fun x => L x^3) (avg A fun x => L x^4)
        (avg A fun x => U x*L x) (avg A fun x => G x*L x)
        (avg A fun x => G x*U x) (avg A fun x => G x*U x*L x)
        (avg A fun x => (U x+d k*G x)*L x^2) := by
  have ha : 0 ≤ avg A (fun x => terms k (U x^2) (U x) (G x) (L x) (L x^2) (L x^3)
      (L x^4) (U x*L x) (G x*L x) (G x*U x) (G x*U x*L x) ((U x+d k*G x)*L x^2)) :=
    div_nonneg (sum_nonneg fun x hx => terms_nonneg sg (hG x hx) (hY x hx) (L x))
      (by positivity)
  simpa only [terms, avg_add, avg_mul_left, avg_const hA] using ha

end
end EMC.Square
