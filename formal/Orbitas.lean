import Celdas

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def coords (n : ℕ) (p : Cell) :=
  (range n).filter fun i => dig p.lo i ≠ dig p.hi i

def wt : ℕ → Cell → ℕ
  | 0,_ => 1
  | n+1,p => (if Nat.beq p.base p.top then 1 else 2) * wt n p.tail

def tag : ℕ → ℕ → Cell → ℕ
  | 0,_,_ => 0
  | n+1,m,p => (if Nat.beq (m%64) 0 then 0 else p.base) + 64 * tag n (m/64) p.tail

def orbit (n : ℕ) (p : Cell) := (coords n p).powerset.image (p.points n)
def bit (F : Family n) (A : Edge n) : ℕ := if A ∈ F then 1 else 0
def score (F : Family n) (p : Cell) := ∑ u ∈ allBits n, bit F (p.points n u)

variable {m : ℕ} {p q : Cell}

lemma wt_eq (p : Cell) : wt n p = 2^(coords n p).card := by
  have hcnt (x : Cell) (v : ℕ) :
      (coords v x).card = ∑ i ∈ range v, (if dig x.lo i ≠ dig x.hi i then 1 else 0:ℕ) := by
    rw [← sum_filter]
    simp [coords]
  induction n generalizing p with
  | zero => simp [wt,coords]
  | succ n ih =>
    rw [wt,ih,hcnt p,hcnt p.tail,sum_range_succ',pow_add]
    simp only [Nat.beq_eq,Cell.base,Cell.top,dig,Cell.tail]
    by_cases h : p.lo % 64 = p.hi % 64 <;> simp [h,Nat.mul_comm] <;> rfl

lemma tag_congr (p q : Cell) (h : ∀ i < n, dig m i ≠ 0 → dig p.lo i = dig q.lo i) :
    tag n m p = tag n m q := by
  induction n generalizing m p q with
  | zero => rfl
  | succ n ih =>
    rw [tag,tag,ih p.tail q.tail (m:=m/64) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]
    by_cases b : m%64=0
    · simp [b]
    · have eq : p.base = q.base := h 0 (Nat.zero_lt_succ _) b
      rw [eq]

lemma same_tag (hp : p.Valid n r m) (hq : q.Valid n r m)
    {u v : Bits} (eq : p.points n u = q.points n v) :
    tag n m p = tag n m q := by
  refine tag_congr _ _ fun i hi e => ?_
  have h := hp.occ_eq u (i+1) hi
  rw [eq,hq.occ_eq v (i+1) hi] at h
  have b := (hp.step i hi).2.2.2 e
  have d := (hq.step i hi).2.2.2 e
  simpa [Cell.val,← b,← d] using h.symm

lemma orbit_disjoint (hp : p.Valid n r m) (hq : q.Valid n r m)
    (e : tag n m p ≠ tag n m q) : Disjoint (orbit n p) (orbit n q) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,eq⟩ := mem_image.mp hx'
  exact e (same_tag hp hq eq.symm)

lemma proj_eq (p : Cell) (u : Bits) : p.points n (u ∩ coords n p) = p.points n u := by
  have e : ∀ t ≤ n, p.val (u ∩ coords n p) t = p.val u t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ i =>
      have hi : i < n := ht
      by_cases h : dig p.lo i = dig p.hi i
      · simp [Cell.val,h]
      · simp [Cell.val,coords,hi,h]
  ext i
  simp [Cell.points,e _ i.isLt.le,e _ (show i.val+1 ≤ n from i.isLt)]

lemma orbit_inj (hp : p.Valid n r m) : Set.InjOn (p.points n) ↑(coords n p).powerset := by
  intro a ha b hb eq
  have lemma1 (i : ℕ) (hi : i ∈ coords n p) : i ∈ a ↔ i ∈ b := by
    have e : i+1 ≤ n := mem_range.mp (mem_filter.mp hi).1
    have hn := (mem_filter.mp hi).2
    have h := hp.occ_eq a (i+1) e
    rw [eq,hp.occ_eq b (i+1) e] at h
    simp only [Cell.val] at h
    split at h <;> split at h <;> simp_all
  ext i
  by_cases hi : i ∈ coords n p
  · exact lemma1 i hi
  · exact iff_of_false (fun h => hi (mem_powerset.mp ha h)) (fun h => hi (mem_powerset.mp hb h))

lemma orbit_card (hp : p.Valid n r m) : (orbit n p).card = wt n p := by
  rw [orbit,card_image_iff.mpr (orbit_inj hp),card_powerset,wt_eq]

lemma orbit_good (hp : p.Valid n r m) :
    orbit n p ⊆ (univ : Finset (Fin n)).powersetCard r := by
  intro A h
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact mem_powersetCard.mpr ⟨subset_univ _,hp.size _⟩

lemma swap_twice (x y : Bits) : symmDiff (symmDiff x y) y = x := by
  ext i
  simp only [mem_symmDiff]
  tauto

lemma swap_sum (q : Bits) (a : Bits) (ha : a ⊆ q) (f : Bits → ℕ) :
    (∑ u ∈ q.powerset, f (symmDiff u a)) = ∑ u ∈ q.powerset, f u := by
  have closed (x : Bits) (hx : x ∈ q.powerset) : symmDiff x a ∈ q.powerset := by
    refine mem_powerset.mpr fun i hi => ?_
    rcases mem_symmDiff.mp hi with h|h
    · exact (mem_powerset.mp hx) h.1
    · exact ha h.1
  refine sum_bij' (fun u _ => symmDiff u a) (fun u _ => symmDiff u a)
    closed closed (fun u _ => swap_twice _ _) (fun u _ => swap_twice _ _) (fun u _ => rfl)

lemma swap_cells (F : Family n) (hp : p.Valid n r m) (v : Bits) :
    (∑ u ∈ (coords n p).powerset, bit F (p.points n (symmDiff u v))) =
      ∑ e ∈ orbit n p, bit F e := by
  rw [orbit,sum_image (orbit_inj hp)]
  let a := v ∩ coords n p
  rw [← swap_sum _ a inter_subset_right (fun u => bit F (p.points n u))]
  refine sum_congr rfl fun u hu => ?_
  rw [← proj_eq p (symmDiff u v)]
  have he : symmDiff u v ∩ coords n p = symmDiff u a := by
    ext i
    have h : i ∈ u → i ∈ coords n p := fun e => mem_powerset.mp hu e
    simp only [a,mem_inter,mem_symmDiff]
    tauto
  rw [he]

lemma score_scale (F : Family n) (hp : p.Valid n r m) :
    wt n p * score F p = 2^n * ∑ e ∈ orbit n p, bit F e := by
  let c := coords n p
  have h (u : Bits) (hu : u ∈ c.powerset) :
      score F p = ∑ v ∈ allBits n, bit F (p.points n (symmDiff u v)) := by
    have sub : u ⊆ range n := Subset.trans (mem_powerset.mp hu) (filter_subset _ _)
    have comm (v : Bits) : symmDiff u v = symmDiff v u := by
      ext i
      simp only [mem_symmDiff]
      tauto
    simp_rw [comm]
    exact (swap_sum (range n) u sub (fun v => bit F (p.points n v))).symm
  calc
    _ = ∑ _ ∈ c.powerset, score F p := by simp [c,wt_eq]
    _ = ∑ u ∈ c.powerset, ∑ v ∈ allBits n, bit F (p.points n (symmDiff u v)) :=
      sum_congr rfl h
    _ = ∑ _ ∈ allBits n, ∑ e ∈ orbit n p, bit F e := by
      rw [sum_comm]
      exact sum_congr rfl (fun v _ => swap_cells F hp v)
    _ = _ := by simp

lemma score_le (F : Family n) (p : Cell) : score F p ≤ 2^n := by
  calc
    score F p ≤ ∑ _ ∈ allBits n, (1:ℕ) := by
      unfold score
      exact sum_le_sum fun u _ => by unfold bit; split <;> omega
    _ = _ := by simp

end Three
