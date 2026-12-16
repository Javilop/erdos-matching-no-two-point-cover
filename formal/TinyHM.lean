import SmallCases
import FiveCore
import InductAll
open Finset Erdos1020Proof
namespace Three.Low
variable {n r k b : ℕ}
set_option maxHeartbeats 2600000

lemma early_of_bound (hk : 1 ≤ k) (hn : 3*(k+1)+1 ≤ n)
    (h : star n (k+1) + 1 ≤ b + (n-(k+1)-2).choose k)
    (eq : twoFive n (k+1) = b)
    (bound : ∀ F : Family n, Game F (k+1) → Far F (k+1) → F.card < b + 1) :
    NontrivialValue n (k+1) (twoFive n (k+1)) := by
  have upper (F : Family n) (L : Legal F (k+1)) (C : LargeCover F) :
      F.card ≤ twoFive n (k+1) := by
    obtain ⟨H,sz,G,O⟩ := shifted_nontrivial (by omega) (by omega) L C
    by_cases w : Far H (k+1)
    · have h' := bound H G w
      omega
    · have h' := outsider_one G (by omega) O w
      omega
  have sz : (segment n 5).card = 5 := segment_count (by omega)
  have L := thick_legal (r:=k+1) sz
  have C := thick_cover (r:=k+1) sz (by omega) (by omega)
  exact ⟨upper,_,L,C,le_antisymm (upper _ L C) (thick_large sz)⟩

theorem early (hr : 2 ≤ r) (hn : 3*r+1 ≤ n) (ht : n < start r) :
    NontrivialValue n r (twoFive n r) := by
  have possible : (r=2 ∧ n=7) ∨ (r=3 ∧ n=10) ∨ (r=3 ∧ n=11) ∨ (r=4 ∧ n=13) ∨ (r=4 ∧ n=14) ∨ (r=5 ∧ n=16) := by
    unfold start at ht
    split_ifs at ht <;> omega
  rcases possible with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact early_of_bound (k:=1) (b:=10) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point7)
  · exact early_of_bound (k:=2) (b:=60) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point10)
  · exact early_of_bound (k:=2) (b:=70) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point11)
  · exact early_of_bound (k:=3) (b:=365) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point13)
  · exact early_of_bound (k:=3) (b:=455) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point14)
  · exact early_of_bound (k:=4) (b:=2256) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun _ => point16)

lemma seed2 (pt : ∀ {F : Family 8}, Game F 2 → Far F 2 → F.card < 11) : Step (start 2) 2 := by
  change Step 8 2
  intro F G W
  have t := pt G W
  have h : 10 + Nat.choose (8-(2+2)) (2-1) = star 8 2 + delta 2 := by decide +kernel
  omega

lemma seed3 (pt : ∀ {F : Family 12}, Game F 3 → Far F 3 → F.card < 81) : Step (start 3) 3 := by
  change Step 12 3
  intro F G W
  have t := pt G W
  have h : 80 + Nat.choose (12-(3+2)) (3-1) = star 12 3 + delta 3 := by decide +kernel
  omega

lemma seed4 (pt : ∀ {F : Family 15}, Game F 4 → Far F 4 → F.card < 567) : Step (start 4) 4 := by
  change Step 15 4
  intro F G W
  have t := pt G W
  have h : 566 + Nat.choose (15-(4+2)) (4-1) = star 15 4 + delta 4 := by decide +kernel
  omega

lemma seed5 (pt : ∀ {F : Family 17}, Game F 5 → Far F 5 → F.card < 2976) : Step (start 5) 5 := by
  change Step 17 5
  intro F G W
  have t := pt G W
  have h : 2975 + Nat.choose (17-(5+2)) (5-1) = star 17 5 + delta 5 := by decide +kernel
  omega

lemma seed6 (pt : ∀ {F : Family 19}, Game F 6 → Far F 6 → F.card < 14295) : Step (start 6) 6 := by
  change Step 19 6
  intro F G W
  have t := pt G W
  have h : 14294 + Nat.choose (19-(6+2)) (6-1) = star 19 6 + delta 6 := by decide +kernel
  omega

lemma seed7 (pt : ∀ {F : Family 22}, Game F 7 → Far F 7 → F.card < 91309) : Step (start 7) 7 := by
  change Step 22 7
  intro F G W
  have t := pt G W
  have h : 91308 + Nat.choose (22-(7+2)) (7-1) = star 22 7 + delta 7 := by decide +kernel
  omega

def answer (n r : ℕ) :=
  if n=3*r then (n-1).choose r else if n < start r then twoFive n r else hmBound n r

theorem value (anchors : Anchors) (hr : 2 ≤ r) (hn : 3*r ≤ n) :
    NontrivialValue n r (answer n r) := by
  unfold answer
  split
  · exact restricted_at_split hr (by omega)
  split
  · exact early hr (by omega) (by omega)
  · exact final_value anchors hr (by omega)

theorem conjecture_bound (anchors : Anchors) (hr : 2 ≤ r) (hn : 3*r ≤ n)
    (F : Family n) (leg : Legal F r) (cov : LargeCover F) :
    F.card ≤ max ((3*r-1).choose r) (max (twoFive n r) (hmBound n r)) := by
  apply ((value anchors hr hn).1 F leg cov).trans
  unfold answer
  split
  · next h => rw [h];exact le_max_left _ _
  · split
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

#print axioms early
#print axioms value
#print axioms conjecture_bound
end Three.Low
