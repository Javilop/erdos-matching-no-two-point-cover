import Reparto

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {F : Family n} {U A B C D : Edge n} {i j : Fin n}

/-- A nonconstant predicate on one layer changes on a single exchange. -/
lemma boundary_edge (P : Edge n → Prop) (a : A.card = r) (b : B.card = r)
    (yes : P A) (no : ¬ P B) :
    ∃ (R : Edge n) (i j : Fin n), R.card+1 = r ∧ i ≠ j ∧ i ∉ R ∧ j ∉ R ∧
      P (insert i R) ∧ ¬ P (insert j R) := by
  classical
  let T := ((univ : Edge n).powersetCard r).filter P
  have mem (e : Edge n) (he : e.card = r) (h : P e) : e ∈ T :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,h⟩
  obtain ⟨M,hm,mi⟩ := exists_min_image T (fun e => (e \ B).card) ⟨A,mem A a yes⟩
  obtain ⟨mm,mp⟩ := mem_filter.mp hm
  have mc := (mem_powersetCard.mp mm).2
  have diff : M ≠ B := fun h => no (h ▸ mp)
  obtain ⟨i,im,ib⟩ := not_subset.mp (show ¬ M ⊆ B from
    fun h => diff (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨j,jb,jm⟩ := not_subset.mp (show ¬ B ⊆ M from
    fun h => diff.symm (eq_of_subset_of_card_le h (by omega)))
  have jr : j ∉ M.erase i := fun h => jm (mem_of_mem_erase h)
  have cut : (M.erase i).card + 1 = r := (card_erase_add_one im).trans mc
  refine ⟨M.erase i,i,j,cut,fun h => jm (h ▸ im),notMem_erase _ _,jr,
    by rwa [insert_erase im],?_⟩
  intro flips
  have low := mi (insert j (M.erase i)) (mem _ ((card_insert_of_notMem jr).trans cut) flips)
  have proper : insert j (M.erase i) \ B ⊂ M \ B := by
    constructor
    · intro x hx
      obtain ⟨h,nx⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp h).resolve_left
        (fun a => nx (a.symm ▸ jb))),nx⟩
    · intro sub
      have h := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨im,ib⟩))).1
      exact notMem_erase i M ((mem_insert.mp h).resolve_left (fun e => jm (e ▸ im)))
  exact (card_lt_card proper).not_ge low

lemma disjoint_supplements (h : r + U.card ≤ n)
    (aa : A ⊆ U) (bb : B ⊆ U) (cc : C ⊆ U) (dd : D ⊆ U)
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r)
    (ab : Disjoint A B) (cd : Disjoint C D)
    (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r) :
    bit F A + bit F B = bit F C + bit F D := by
  obtain ⟨X,x,ux⟩ := spare_one h
  have := every_partition hr hn L e a b x ab (ux.mono_left aa) (ux.mono_left bb)
  have := every_partition hr hn L e c d x cd (ux.mono_left cc) (ux.mono_left dd)
  omega

lemma delta_step (hr : 0 < r) (hn : 3*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r)
    (a : A.card+1=r) (b : B.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B) (ab : Disjoint A B)
    (yes : insert i A ∈ F) (no : insert j A ∉ F) :
    insert i B ∈ F ∧ insert j B ∉ F := by
  let W := insert i (insert j (A ∪ B))
  have cap : r + W.card ≤ n := by
    have := card_union_le A B
    have := card_insert_le j (A ∪ B)
    have h : W.card ≤ _ := card_insert_le i _
    omega
  have wi : i ∈ W := mem_insert_self _ _
  have wj : j ∈ W := mem_insert_of_mem (mem_insert_self _ _)
  have sub : A ∪ B ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have u := subset_union_left.trans sub
  have v := subset_union_right.trans sub
  have h := disjoint_supplements cap (insert_subset wi u) (insert_subset wj v)
    (insert_subset wj u) (insert_subset wi v)
    ((card_insert_of_notMem ia).trans a) ((card_insert_of_notMem jb).trans b)
    ((card_insert_of_notMem ja).trans a) ((card_insert_of_notMem ib).trans b)
    (disjoint_insert_left.mpr ⟨by simp [ne,ib],disjoint_insert_right.mpr ⟨ja,ab⟩⟩)
    (disjoint_insert_left.mpr ⟨by simp [ne.symm,jb],disjoint_insert_right.mpr ⟨ia,ab⟩⟩)
    hr hn L e
  simp only [bit,if_pos yes,if_neg no] at h
  split_ifs at h <;> first | omega | tauto

#print axioms delta_step

end Three
