-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An exact checker for signs of univariate rational expressions.
The variable z ranges over the nonnegative reals. A positive constant
coefficient and nonnegative higher coefficients suffice. All coefficient
arithmetic below takes place by kernel reduction on lists of integers.
-/

namespace EMC.Cert.Poly

abbrev Coeffs := List ℤ

noncomputable def ev : Coeffs → ℝ → ℝ
  | [], _ => 0
  | i :: is, z => i + z * ev is z

def plus : Coeffs → Coeffs → Coeffs
  | [], bs => bs
  | as, [] => as
  | i :: is, j :: js => (i+j) :: plus is js

def scale (i : ℤ) : Coeffs → Coeffs
  | [] => []
  | j :: js => (i*j) :: scale i js

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | [i], bs => scale i bs
  | i :: j :: is, bs => plus (scale i bs) (0 :: times (j :: is) bs)

def pos : Coeffs → Bool
  | [] => false
  | i :: is => decide (0 < i) && is.all (fun j => decide (0 ≤ j))

theorem ev_plus (as bs : Coeffs) (z : ℝ) :
    ev (plus as bs) z = ev as z + ev bs z := by
  induction as generalizing bs with
  | nil => simp [plus, ev]
  | cons i is ih =>
    cases bs with
    | nil => simp [plus, ev]
    | cons j js => simp [plus, ev, ih]; ring

theorem ev_scale (i : ℤ) (as : Coeffs) (z : ℝ) :
    ev (scale i as) z = i * ev as z := by
  induction as with
  | nil => simp [ev, scale]
  | cons j js ih => simp [ev, scale, ih]; ring

theorem ev_times (as bs : Coeffs) (z : ℝ) :
    ev (times as bs) z = ev as z * ev bs z := by
  induction as with
  | nil => simp [times, ev]
  | cons i is ih =>
    cases is with
    | nil => simp [times, ev, ev_scale]
    | cons j js =>
      rw [times, ev_plus, ev_scale, ev, ih]
      simp [ev]
      ring

theorem ev_pos {as : Coeffs} {z : ℝ} (h : pos as) (hz : 0 ≤ z) :
    0 < ev as z := by
  have nn : ∀ bs : Coeffs, (∀ i ∈ bs, 0 ≤ i) → 0 ≤ ev bs z := by
    intro bs
    induction bs with
    | nil => simp [ev]
    | cons i is ih =>
      simp only [List.forall_mem_cons, ev]
      exact fun ⟨h₁,h₂⟩ => add_nonneg (by exact_mod_cast h₁) (mul_nonneg hz (ih h₂))
  cases as with
  | nil => simp [pos] at h
  | cons i is =>
    simp [pos] at h
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1 : (0:ℝ) < i)
      (mul_nonneg hz (nn is h.2))

/-- An expression and its rational function certificate. When the check succeeds,
the denominator is positive and the evaluation agrees with the expression. -/
structure E where
  val : ℝ → ℝ
  num : Coeffs
  den : Coeffs
  ok : Bool
  sound : ∀ z, 0 ≤ z → ok → 0 < ev den z ∧ val z = ev num z / ev den z

noncomputable section

instance (n : ℕ) : OfNat E n where
  ofNat := ⟨fun _ => (n : ℝ), [n], [1], true, by simp [ev]⟩

/- The literals zero and one must evaluate to the corresponding real literals. -/
instance : OfNat E 0 where
  ofNat := ⟨fun _ => 0, [0], [1], true, by simp [ev]⟩

instance : OfNat E 1 where
  ofNat := ⟨fun _ => 1, [1], [1], true, by simp [ev]⟩

def var : E := ⟨id, [0,1], [1], true, by simp [ev]⟩
def prod (as : Coeffs) : Coeffs → Coeffs
  | [j] => scale j as
  | bs => times as bs

theorem ev_prod (as bs : Coeffs) (z : ℝ) :
    ev (prod as bs) z = ev as z * ev bs z := by
  cases bs with
  | nil => simp [prod, ev_times]
  | cons i is =>
    cases is with
    | nil => simp [prod, ev, ev_scale, mul_comm]
    | cons j js => simp [prod, ev_times]

instance : Add E where
  add f g :=
    ⟨fun z => f.val z + g.val z,
      plus (prod f.num g.den) (prod f.den g.num),
      prod f.den g.den, f.ok && g.ok, by
        intro z hz hok
        obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp hok
        obtain ⟨pf,ef⟩ := f.sound z hz hf
        obtain ⟨pg,eg⟩ := g.sound z hz hg
        simp only [ev_plus, ev_prod, ef, eg]
        exact ⟨mul_pos pf pg, div_add_div _ _ pf.ne' pg.ne'⟩⟩

instance : Neg E where
  neg f :=
    ⟨fun z => -f.val z, scale (-1) f.num, f.den, f.ok, by
      intro z hz hok
      obtain ⟨pf,ef⟩ := f.sound z hz hok
      simp [ef, ev_scale, pf, neg_div]⟩

instance : Sub E where sub f g := f + -g

instance : Mul E where
  mul f g :=
    ⟨fun z => f.val z * g.val z, prod f.num g.num, prod f.den g.den, f.ok && g.ok, by
      intro z hz hok
      obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp hok
      obtain ⟨pf,ef⟩ := f.sound z hz hf
      obtain ⟨pg,eg⟩ := g.sound z hz hg
      simp only [ev_prod, ef, eg]
      exact ⟨mul_pos pf pg, div_mul_div_comm ..⟩⟩

instance : Div E where
  div f g :=
    ⟨fun z => f.val z / g.val z, prod f.num g.den, prod f.den g.num,
      f.ok && g.ok && pos g.num, by
        intro z hz hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨pf,ef⟩ := f.sound z hz hok.1.1
        obtain ⟨pg,eg⟩ := g.sound z hz hok.1.2
        simp only [ev_prod, ef, eg]
        exact ⟨mul_pos pf (ev_pos hok.2 hz), by rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm]⟩⟩

def sq (f : E) : E :=
  { f * f with
    val := fun z => (f.val z)^2
    sound := by
      intro z hz hok
      rw [pow_two]
      exact (f*f).sound z hz hok }

def lt (f g : E) : Bool := (g-f).ok && pos (g-f).num
/-- Replace an intermediate expression by a smaller one when computing a
certificate, verifying equality by cross multiplication of polynomials.
For constant input compression is unnecessary. -/
def short (f g : E) : E :=
  let c := decide (1 < f.den.length)
  ⟨f.val, if c then g.num else f.num, if c then g.den else f.den,
    f.ok && (!c || (g.ok && (prod f.num g.den == prod g.num f.den))), by
      intro z hz hok
      obtain ⟨ho,he⟩ := Bool.and_eq_true_iff.mp hok
      obtain ⟨pf,ef⟩ := f.sound z hz ho
      by_cases hc : c = true
      · simp [hc] at he ⊢
        obtain ⟨pg,eg⟩ := g.sound z hz he.1
        refine ⟨pg, ?_⟩
        rw [ef, div_eq_div_iff pf.ne' pg.ne', ← ev_prod, ← ev_prod, he.2]
      · simp [hc, pf, ef]⟩

theorem lt_sound {f g : E} (h : lt f g) {z : ℝ} (hz : 0 ≤ z) :
    f.val z < g.val z := by
  obtain ⟨ho,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pd,e⟩ := (g-f).sound z hz ho
  apply sub_pos.mp
  change 0 < (g-f).val z
  rw [e]
  exact div_pos (ev_pos hp hz) pd

end

end EMC.Cert.Poly
