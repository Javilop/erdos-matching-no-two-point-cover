module

public import Mathlib.Tactic

@[expose] public section

/-! Shared conventions for uniform layers. All averages are zero on the empty layer. -/

open Finset

noncomputable section

namespace EMC

variable {α : Type*}

def NoThree (F : Finset (Finset α)) : Prop :=
  ¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z

def avg (A : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

abbrev layer (k : ℕ) (s : Finset α) := s.powersetCard k

def kap (n k : ℝ) : ℝ := k * (n - k) / (n * (n - 1))

def lin (c : α → ℝ) (X : Finset α) : ℝ := ∑ i ∈ X, c i

variable [DecidableEq α]

def ind (F : Finset (Finset α)) (X : Finset α) : ℝ := if X ∈ F then 1 else 0

def K (k : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  avg (layer k (s \ X)) f

variable [Fintype α]

def coeff (k : ℕ) (G : Finset α → ℝ) (i : α) : ℝ :=
  (avg (layer k univ) (fun X => G X * if i ∈ X then 1 else 0) -
    k / (Fintype.card α : ℝ) * avg (layer k univ) G) / kap (Fintype.card α) k

def delta (k : ℕ) (i j : α) (f : Finset α → ℝ) : ℝ :=
  avg (layer (k-1) (univ \ {i,j})) fun A => f (insert i A) - f (insert j A)

def ShiftMono [LT α] (k : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ i j, i < j → ∀ A ∈ layer (k-1) (univ \ {i,j}), f (insert j A) ≤ f (insert i A)

def U (k : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  1 - K k univ f X / ((k:ℝ) / (2*k+1))

def Y (k : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ := f X * U k f X

def H (k : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  avg (layer k (univ \ X)) fun B =>
    avg (layer k ((univ \ X) \ B)) fun C => (1 - f B) * (1 - f C)

end EMC
