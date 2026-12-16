import Orientar

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def Claim (n r bound : ℕ) : Prop :=
  ∀ F : Family n, (∀ e ∈ F, e.card = r) → ¬ HasMatching F 3 → F.card ≤ bound

theorem close {bound : ℕ} (pos : 0 < r)
    (th : ∀ F : Family n, Game F r → F.card ≤ bound) : Claim n r bound := by
  intro F hno hfree
  obtain ⟨A,hc,hu,hm,hs⟩ := exists_leftShifted_matchingFree F hno hfree
  rw [← hc]
  exact th A ⟨pos,hs,hu,hm⟩

/-- The two sections obtained at the last point. -/
def lifted (j : Bool) (a : Edge n) : Edge (n+1) :=
  if j then insert (Fin.last n) (a.map Fin.castSuccEmb) else a.map Fin.castSuccEmb

def part (F : Family (n+1)) (j : Bool) : Family n :=
  univ.filter (fun a => lifted j a ∈ F)

@[simp] lemma mem_part {F : Family (n+1)} {a : Edge n} {j : Bool} :
    a ∈ part F j ↔ lifted j a ∈ F := by simp [part]

@[simp] lemma last_not (a : Edge n) : Fin.last n ∉ a.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  have v := congrArg Fin.val e
  exact i.isLt.ne (show i.val = n from v)

@[simp] lemma lower_in {a : Edge n} {x : Fin n} {b : Bool} :
    x.castSucc ∈ lifted b a ↔ x ∈ a := by
  have ne : x.castSucc ≠ Fin.last n := fun h => x.isLt.ne (congrArg Fin.val h)
  have he : x.castSucc ∈ a.map Fin.castSuccEmb ↔ x ∈ a := by
    exact mem_map' Fin.castSuccEmb
  cases b <;> simp [lifted,he,ne]

theorem split_card (F : Family (n+1)) :
    F.card ≤ (part F false).card + (part F true).card := by
  have sub : F ⊆ ((part F false).image (lifted false)) ∪
      ((part F true).image (lifted true)) := by
    intro x h
    let a : Edge n := univ.filter (fun i => i.castSucc ∈ x)
    have h1 (j : Bool) (p : Fin.last n ∈ x ↔ j = true) : lifted j a = x := by
      ext t
      induction t using Fin.lastCases with
      | last => cases j <;> simp [lifted,p]
      | cast i => rw [lower_in]; simp [a]
    by_cases b : Fin.last n ∈ x
    · have eq := h1 true (by simp [b])
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_part.mpr (eq.symm ▸ h),eq⟩)
    · have eq := h1 false (by simp [b])
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_part.mpr (eq.symm ▸ h),eq⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

lemma part_free {F : Family (n+1)} (G : Game F r) (cap : 3*r ≤ n+1)
    (j : Bool) : ¬ HasMatching (part F j) 3 := by
  rintro ⟨M,sub,H,pr⟩
  let e := (equivFinOfCardEq H).symm
  let A (i : Fin 3) := (e i).val
  let B (i : Fin 3) := lifted j (A i)
  have hB (i : Fin 3) : B i ∈ F := mem_part.mp (sub (e i).property)
  apply G.free
  apply schedule G.sh G.pos G.uniform B hB
  intro t ht
  by_cases h : t ≤ n
  · have dis : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i => cut (B i) t) := by
      have low (i : Fin 3) : cut (B i) t ⊆ (A i).map Fin.castSuccEmb := by
        intro a ha
        obtain ⟨hab,hat⟩ := mem_filter.mp ha
        have hn : a ≠ Fin.last n := fun eq => by
          rw [eq] at hat
          change n < t at hat
          omega
        unfold B lifted at hab
        split at hab
        · exact (mem_insert.mp hab).resolve_left hn
        · exact hab
      intro i _ l _ ne
      have notEq : A i ≠ A l := fun x => ne (e.injective (Subtype.ext x))
      have sep : Disjoint (A i) (A l) := pr (e i).property (e l).property notEq
      exact Disjoint.mono (low i) (low l) ((disjoint_map Fin.castSuccEmb).mpr sep)
    unfold occ
    rw [← card_biUnion dis]
    apply le_trans _ (card_range t).le
    apply card_le_card_of_injOn Fin.val
    · intro a ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact mem_range.mpr (mem_filter.mp hi).2
    · exact Fin.val_injective.injOn
  · have eq : t = n+1 := by omega
    subst t
    calc
      _ = ∑ _ : Fin 3, r := by
        apply sum_congr rfl
        intro i _
        rw [occ_last,G.uniform _ (hB i)]
      _ = 3*r := by simp
      _ ≤ _ := cap

def star (n r : ℕ) := n.choose r - (n-2).choose r

lemma star_pascal (hn : 2 ≤ n) : star (n+1) (r+1) = star n (r+1) + star n r := by
  unfold star
  rw [show n+1-2=(n-2)+1 by omega,Nat.choose_succ_succ,Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one]
  have h := Nat.choose_le_choose r (Nat.sub_le n 2)
  have hh := Nat.choose_le_choose (r+1) (Nat.sub_le n 2)
  omega

lemma extend (hn : 2 ≤ n) (cap : 3*(r+1) ≤ n+1) (h0 : Claim n (r+1) (star n (r+1)))
    (h1 : Claim n r (star n r)) : Claim (n+1) (r+1) (star (n+1) (r+1)) := by
  apply close (by omega)
  intro F G
  rw [star_pascal hn]
  apply le_trans (split_card F)
  refine Nat.add_le_add (h0 _ ?_ (part_free G cap false)) (h1 _ ?_ (part_free G cap true))
  · intro a ha
    have := G.uniform _ (mem_part.mp ha)
    simpa [lifted] using this
  · intro a ha
    have v := G.uniform _ (mem_part.mp ha)
    simp [lifted] at v
    exact v

end Three
