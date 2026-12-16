import Nucleo

open Finset Erdos1020Proof
namespace Three
variable {n r : ℕ} {F : Family n} {p : Cell}

/-- An outside member different from the first possible outside member. -/
def Far (F : Family n) (r : ℕ) : Prop :=
  ∃ A ∈ outs F, ∃ y ∈ A, r + 2 ≤ y.val

def limit (r t : ℕ) := min (t-2) (if t ≤ r+2 then r-1 else r)

lemma prefix_bound (G : Game F r) {A : Edge n} (ha : A ∈ outs F)
    {y : Fin n} (hy : y ∈ A) (hy' : r + 2 ≤ y.val)
    (t : ℕ) (ht : t ≤ n) : occ A t ≤ limit r t := by
  obtain ⟨hf,ho⟩ := mem_filter.mp ha
  have sa := G.uniform _ hf
  have sub : cut A t ⊆ A := filter_subset _ _
  have small : occ A t ≤ t - 2 := by
    have cap : cut A t ⊆ (segment n t \ segment n 2) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨segment_mem.mpr h2,
        fun h => ((empty_prefix _ _).mp ho i h1).not_gt (segment_mem.mp h)⟩
    by_cases h : 2 ≤ t
    · have h2 : segment n 2 ⊆ segment n t :=
        fun i hi => segment_mem.mpr ((segment_mem.mp hi).trans_le h)
      have := card_le_card cap
      rw [card_sdiff_of_subset h2,segment_count ht,segment_count (h.trans ht)] at this
      exact this
    · apply le_trans _ (Nat.zero_le _)
      have z : cut A t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h1 := (mem_filter.mp hi).2
        have h2 := (empty_prefix _ _).mp ho i (mem_filter.mp hi).1
        omega
      simp [occ,z]
  refine le_min small ?_
  split
  · have ss : cut A t ⊂ A := by
      refine ⟨sub, fun q => ?_⟩
      have := (mem_filter.mp (q hy)).2
      omega
    unfold occ
    have := card_lt_card ss
    omega
  · exact (card_le_card sub).trans sa.le

lemma supply (G : Game F r) (ha : Far F r) (v : p.Valid n r 0)
    (bd : ∀ t : Fin (n+1), limit r t.val ≤ p.low t.val) :
    score F p = 2^n := by
  obtain ⟨A,hA,y,hy,hy'⟩ := ha
  have f := (mem_filter.mp hA).1
  have included (u : Bits) : p.points n u ∈ F := by
    apply move_earlier G.sh A _ f ((G.uniform _ f).trans (v.size u).symm)
    intro t ht
    rw [v.occ_eq u t ht]
    exact (prefix_bound G hA hy hy' t ht).trans
      ((bd ⟨t,by omega⟩).trans (v.bounds u t ht).1)
  unfold score
  simp [bit,included]

lemma score_one (F : Family n) (x : ℕ) :
    score F ⟨x,x⟩ = 0 ∨ score F ⟨x,x⟩ = 2^n := by
  let c : Cell := ⟨x,x⟩
  have eql (u : Bits) (i : ℕ) : c.val u i = c.val ∅ i := by
    cases i <;> simp [Cell.val,c]
  have h (u : Bits) : c.points n u = c.points n ∅ := by
    ext z
    simp only [Cell.points,mem_filter,eql u]
  have e : score F c = 2^n * bit F (c.points n ∅) := by
    unfold score
    calc
      _ = ∑ _ ∈ allBits n, bit F (c.points n ∅) :=
        sum_congr rfl fun u _ => congrArg (bit F) (h u)
      _ = _ := by simp
  change score F c = 0 ∨ score F c = 2^n
  rw [e]
  unfold bit
  split <;> simp

lemma few (G : Game F r) (hn : r+2 ≤ n) (h : ¬ Far F r) :
    (outs F).card ≤ 1 := by
  let E := segment n (r+2) \ segment n 2
  have c : E.card = r := by
    have s : segment n 2 ⊆ segment n (r+2) :=
      fun x hx => segment_mem.mpr ((segment_mem.mp hx).trans_le (by omega))
    unfold E
    rw [card_sdiff_of_subset s, segment_count hn,segment_count (show 2 ≤ n by omega)]
    omega
  have inc : outs F ⊆ {E} := by
    intro a ha
    apply mem_singleton.mpr
    apply eq_of_subset_of_card_le _ (c.trans (G.uniform _ (mem_filter.mp ha).1).symm).le
    intro x hx
    refine mem_sdiff.mpr ⟨segment_mem.mpr ?_, fun h' => ?_⟩
    · exact lt_of_not_ge (fun e => h ⟨a,ha,x,hx,e⟩)
    · exact ((empty_prefix _ _).mp (mem_filter.mp ha).2 _ hx).not_gt (segment_mem.mp h')
  simpa only [card_singleton] using card_le_card inc

#print axioms supply
#print axioms few
end Three
