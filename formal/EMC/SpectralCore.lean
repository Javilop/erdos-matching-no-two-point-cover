module

public import EMC.Basic

@[expose] public section

/-! # A finite filtration argument for slice operators

A function has order at least j when all its moments of degree below j vanish.
A symmetric operator that acts by a nonnegative scalar modulo higher order at
each step is positive semidefinite. The proof uses finite orthogonal projection
and works even if some of the scalars coincide. -/

open Finset

noncomputable section
namespace EMC.Spec

variable {α : Type*}

def dot (A : Finset α) (f g : α → ℝ) : ℝ := avg A fun x => f x * g x

section
variable (A : Finset α) (f g h : α → ℝ) (r : ℝ)

theorem comm : dot A f g = dot A g f := by simp [dot, mul_comm]

theorem sub : dot A (fun x => f x - g x) h = dot A f h - dot A g h := by
  simp [dot, avg, sub_mul, sum_sub_distrib, sub_div]

theorem add : dot A (fun x => f x + g x) h = dot A f h + dot A g h := by
  simp [dot, avg, add_mul, sum_add_distrib, add_div]

theorem scale : dot A (fun x => r * f x) h = r * dot A f h := by
  simp [dot, avg, mul_assoc, ← mul_sum, mul_div_assoc]

theorem nonneg : 0 ≤ dot A f f := by
  unfold dot avg
  exact div_nonneg (sum_nonneg fun x _ => mul_self_nonneg _) (by positivity)

theorem dot_zero (hf : dot A f f = 0) : dot A f g = 0 := by
  by_cases h : A.Nonempty
  · have hA : (A.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    have hz := (div_eq_zero_iff.mp hf).resolve_right hA
    have hx := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ A) => mul_self_nonneg (f x))).mp hz
    unfold dot avg
    rw [sum_eq_zero, zero_div]
    intro x h
    rw [mul_self_eq_zero.mp (hx x h), zero_mul]
  · simp [dot, avg, not_nonempty_iff_eq_empty.mp h]

/-- Gram-Schmidt, in a form that also covers degenerate inner products. -/
theorem project {ι : Type*} (m : ι → α → ℝ) (B : Finset ι) :
    ∃ g, (∀ i ∈ B, dot A g (m i) = 0) ∧
      ∀ h, (∀ i ∈ B, dot A h (m i) = 0) → dot A f h = dot A g h := by
  classical
  induction B using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simp, fun _ _ => rfl⟩
  | @insert i B hi ih =>
    obtain ⟨g, hg, pg⟩ := ih f
    obtain ⟨v, hv, pv⟩ := ih (m i)
    have eq : ∀ h, (∀ j ∈ B, dot A h (m j) = 0) → dot A h (m i) = dot A v h :=
      fun h hh => (comm _ _ _).trans (pv h hh)
    by_cases hz : dot A v v = 0
    · refine ⟨g, ?_, fun h hh => pg h (fun j hj => hh j (mem_insert_of_mem hj))⟩
      rw [forall_mem_insert]
      exact ⟨(eq _ hg).trans (dot_zero _ _ _ hz), hg⟩
    let r := dot A v g / dot A v v
    refine ⟨fun x => g x - r * v x, ?_, ?_⟩
    · simp only [forall_mem_insert, sub, scale]
      rw [eq g hg, eq v hv, show r * dot A v v = _ from div_mul_cancel₀ _ hz]
      exact ⟨sub_self _, fun j hj => by rw [hg j hj, hv j hj, mul_zero, sub_zero]⟩
    intro h hh
    rw [forall_mem_insert] at hh
    rw [sub, scale, ← eq h hh.2, hh.1, mul_zero, sub_zero, pg _ hh.2]

end

variable [DecidableEq α] {s : Finset α} {k j : ℕ}

def inc (B X : Finset α) : ℝ := if B ⊆ X then 1 else 0

def Van (s : Finset α) (k j : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ B ⊆ s, B.card < j → dot (layer k s) f (inc B) = 0

theorem project_van (s : Finset α) (k j : ℕ) (f : Finset α → ℝ) :
    ∃ g, Van s k j g ∧
      ∀ h, Van s k j h → dot (layer k s) f h = dot (layer k s) g h := by
  simpa only [Van, mem_filter, mem_powerset, and_imp] using
    project (layer k s) f inc (s.powerset.filter fun B => B.card < j)

theorem van_top {f : Finset α → ℝ} (hj : k < j) (hf : Van s k j f) (g : Finset α → ℝ) :
    dot (layer k s) f g = 0 := by
  unfold dot avg
  rw [sum_eq_zero, zero_div]
  intro X hX
  obtain ⟨hXs, hXk⟩ := mem_powersetCard.mp hX
  have h := hf X hXs (hXk ▸ hj)
  unfold dot avg at h
  rw [sum_eq_single_of_mem X hX] at h
  · have hn : ((layer k s).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨_,hX⟩).ne'
    have h0 := (div_eq_zero_iff.mp h).resolve_right hn
    simp [inc] at h0
    simp [h0]
  intro Y hY hne
  have hy : ¬ X ⊆ Y := fun hsub =>
    hne (eq_of_subset_of_card_le hsub (by rw [hXk, (mem_powersetCard.mp hY).2])).symm
  simp [inc, hy]

theorem psd (T : (Finset α → ℝ) → Finset α → ℝ)
    (symm : ∀ f g, dot (layer k s) (T f) g = dot (layer k s) (T g) f)
    (lead : ∀ i, j ≤ i → i ≤ k → ∀ f, Van s k i f →
      ∃ r : ℝ, 0 ≤ r ∧ Van s k (i+1) (fun X => T f X - r * f X))
    (f : Finset α → ℝ) (hf : Van s k j f) :
    0 ≤ dot (layer k s) (T f) f := by
  suffices ∀ n i : ℕ, k < i+n → j ≤ i → ∀ g, Van s k i g → 0 ≤ dot (layer k s) (T g) g by
    exact this (k+1) j (by omega) le_rfl f hf
  intro n
  induction n with
  | zero =>
    intro i hn _ g hg
    rw [comm, van_top (by omega) hg]
  | succ n ih =>
    intro i hn hi g hg
    by_cases hik : k < i
    · rw [comm, van_top hik hg]
    obtain ⟨v, hv, pv⟩ := project_van s k (i+1) g
    obtain ⟨r, hr, hT⟩ := lead i hi (by omega) _ hg
    have hv' : Van s k i v := fun B hB h => hv B hB (by omega)
    obtain ⟨t, _, ht⟩ := lead i hi (by omega) _ hv'
    have p := pv _ hT
    have q := pv _ ht
    have e := pv _ hv
    rw [comm _ g _, comm _ v _, sub, sub, scale, scale, symm g v, e] at p
    rw [comm _ g _, comm _ v _, sub, sub, scale, scale, comm _ v g, e] at q
    have u := nonneg (layer k s) (fun X => g X - v X)
    rw [sub, comm _ g _, comm _ v _, sub, sub, comm _ v g, e] at u
    have w := ih (i+1) (by omega) (by omega) v hv
    linarith only [p, q, w, mul_nonneg hr u]

end EMC.Spec
