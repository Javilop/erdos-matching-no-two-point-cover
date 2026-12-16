import Primeros
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def Sharp (n r b : ℕ) : Prop :=
  Claim n r b ∧ ∃ F : Family n, (∀ a ∈ F, a.card = r) ∧ ¬ HasMatching F 3 ∧ F.card = b

lemma lowerStar (h : 2 ≤ n) (r : ℕ) :
    ∃ F : Family n, (∀ a ∈ F, a.card = r) ∧ ¬ HasMatching F 3 ∧ F.card = star n r := by
  let V := (univ : Finset (Fin n))
  have card : V.card = n := by simp [V]
  obtain ⟨C,hC,cn⟩ := exists_subset_card_eq (show 2 ≤ V.card from (by omega))
  let W := V \ C
  have wc : W.card = n-2 := by rw [show W = V \ C from rfl,card_sdiff_of_subset hC,card,cn]
  let F := V.powersetCard r \ W.powersetCard r
  have unif : ∀ a ∈ F, a.card = r := fun a ha =>
    (mem_powersetCard.mp (mem_sdiff.mp ha).1).2
  refine ⟨F,unif,?_,?_⟩
  · rintro ⟨M,sub,sz,dis⟩
    have meet (a : Edge n) (ha : a ∈ M) : (a ∩ C).Nonempty := by
      by_contra hb
      have hw : a ⊆ W := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,
          fun hc => hb ⟨x,mem_inter.mpr ⟨hx,hc⟩⟩⟩
      exact (mem_sdiff.mp (sub ha)).2 (mem_powersetCard.mpr ⟨hw,unif a (sub ha)⟩)
    have hdis : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ C) := by
      intro a ha b hb ne
      exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
    have b : M.biUnion (fun a => a ∩ C) ⊆ C := by
      intro x hx
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp he).2
    have large : 3 ≤ C.card := by
      calc
        3 = ∑ _ ∈ M, (1:ℕ) := by simp [sz]
        _ ≤ ∑ a ∈ M, (a ∩ C).card := sum_le_sum fun a ha => card_pos.mpr (meet a ha)
        _ = _ := (card_biUnion hdis).symm
        _ ≤ _ := card_le_card b
    omega
  · have sub : W.powersetCard r ⊆ V.powersetCard r :=
      powersetCard_mono sdiff_subset
    unfold F star
    rw [card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,card,wc]



/-- The family consisting of all r-subsets of any m vertices, m < 4r. -/
lemma lowerClique (m : ℕ) (hm : m ≤ n) (hs : m < 3*r) :
    ∃ F : Family n, (∀ a ∈ F, a.card = r) ∧ ¬ HasMatching F 3 ∧ F.card = m.choose r := by
  obtain ⟨C,_,sz⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin n)).card by simpa)
  refine ⟨C.powersetCard r,fun _ ha => (mem_powersetCard.mp ha).2,?_,by
    rw [card_powersetCard, sz]⟩
  rintro ⟨M,sub,Msz,dis⟩
  have sm : M.biUnion id ⊆ C := by
    intro x h
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp (sub ha)).1 hx
  have le := card_le_card sm
  have u : ∀ a ∈ M, (id a).card = r := fun _ h => (mem_powersetCard.mp (sub h)).2
  rw [card_biUnion dis, sum_const_nat u, Msz, sz] at le
  omega

lemma small (h : n < 3*r) : Sharp n r (n.choose r) := by
  refine ⟨?_,lowerClique n le_rfl h⟩
  intro F uni _
  have sub : F ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun a ha => mem_powersetCard.mpr ⟨subset_univ _,uni a ha⟩
  simpa [card_powersetCard] using card_le_card sub

/-- Count relabellings under which a fixed edge belongs to F. -/
def visits (F : Family n) (a : Edge n) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), bit F (a.map σ.toEmbedding)

lemma visits_eq (F : Family n) {a b : Edge n} (e : a.card = b.card) :
    visits F a = visits F b := by
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_map_finset_eq a b e
  subst b
  unfold visits
  refine sum_bij' (fun σ _ => ρ.symm.trans σ) (fun σ _ => ρ.trans σ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro σ _
    ext x; simp
  · intro σ _
    ext x; simp
  · intro σ _
    rw [map_map,← Equiv.trans_toEmbedding]
    have h : ρ.trans (ρ.symm.trans σ) = σ := by ext x; simp
    rw [h]

lemma census (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (σ : Equiv.Perm (Fin n)) :
    ∑ a ∈ (univ : Finset (Fin n)).powersetCard r, bit F (a.map σ.toEmbedding)
      = F.card := by
  let V := (univ : Finset (Fin n)).powersetCard r
  have memb (τ : Equiv.Perm (Fin n)) (a : Edge n) (h : a ∈ V) :
      a.map τ.toEmbedding ∈ V :=
    mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp h).2⟩
  have canc (τ : Equiv.Perm (Fin n)) (a : Edge n) :
      (a.map τ.toEmbedding).map τ.symm.toEmbedding = a := by
    rw [map_map,← Equiv.trans_toEmbedding,Equiv.self_trans_symm]
    simp
  calc
    _ = ∑ a ∈ V, bit F a := by
      exact sum_bij' (fun a _ => a.map σ.toEmbedding) (fun a _ => a.map σ.symm.toEmbedding)
        (memb σ) (memb σ.symm) (fun a _ => canc σ a) (fun a _ => canc σ.symm a)
        (fun a _ => rfl)
    _ = F.card := by
      have h : V.filter (· ∈ F) = F := by
        ext a
        exact mem_filter.trans ⟨And.right,fun p =>
          ⟨mem_powersetCard.mpr ⟨subset_univ _,u a p⟩,p⟩⟩
      simp only [bit, sum_boole, h, Nat.cast_id]

lemma total_visits (F : Family n) (u : ∀ a ∈ F, a.card = r)
    {a : Edge n} (s : a.card = r) :
    n.choose r * visits F a = Fintype.card (Equiv.Perm (Fin n)) * F.card := by
  let V := (univ : Finset (Fin n)).powersetCard r
  have t : ∀ b ∈ V, visits F b = visits F a := fun b hb =>
    visits_eq F ((mem_powersetCard.mp hb).2.trans s.symm)
  have size : V.card = n.choose r := by simp [V,card_powersetCard]
  rw [← size,← sum_const_nat t]
  unfold visits
  rw [sum_comm]
  exact (sum_const_nat (fun σ _ => census F u σ)).trans (by rw [card_univ])

/-- Three consecutive blocks of r points. -/
def place (hn : 3*r = n) (i : Fin 3) (j : Fin r) : Fin n :=
  ⟨i.val*r + j.val,by
    have le := Nat.mul_le_mul_right r i.isLt
    rw [Nat.succ_mul] at le
    omega⟩

def bunch (hn : 3*r = n) (i : Fin 3) : Edge n := univ.image (place hn i)

lemma bsize (h : 3*r = n) (i : Fin 3) : (bunch h i).card = r := by
  have inj : Function.Injective (place h i) := by
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : i.val*r+x.val = i.val*r+y.val))
  rw [bunch,card_image_of_injective _ inj]
  simp

lemma bdis (h : 3*r = n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (bunch h i) (bunch h j) := by
  have lt {a b : Fin 3} (u : a < b) (x y : Fin r) :
      place h a x < place h b y := by
    apply Fin.lt_def.mpr
    have v := Nat.mul_le_mul_right r (show a.val + 1 ≤ b.val from u)
    rw [Nat.succ_mul] at v
    dsimp [place]
    omega
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,he⟩ := mem_image.mp hw
  rcases ne.lt_or_gt with lo | hi
  · exact (lt lo x y).ne he.symm
  · exact (lt hi y x).ne he

lemma at_most_two (F : Family n) (free : ¬ HasMatching F 3)
    (b : Fin 3 → Edge n) (ds : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (nz : ∀ i, (b i).Nonempty) : ∑ i, bit F (b i) ≤ 2 := by
  have inj : Function.Injective b := by
    intro i j e
    by_contra ne
    obtain ⟨x,hx⟩ := nz i
    exact disjoint_left.mp (ds i j ne) hx (e ▸ hx)
  let S := (univ : Finset (Fin 3)).filter (fun i => b i ∈ F)
  have miss : ¬ ∀ i, b i ∈ F := by
    intro all
    apply free
    refine ⟨univ.image b,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact all i
    · rw [card_image_of_injective _ inj]
      simp
    · intro a ha c hc ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact ds i j (fun e => ne (by rw [e]))
  have proper : S ⊂ (univ : Finset (Fin 3)) :=
    ⟨subset_univ _,fun sub => miss (fun i => (mem_filter.mp (sub (mem_univ i))).2)⟩
  have h : S.card < 3 := by simpa using card_lt_card proper
  simp only [bit, sum_boole, Nat.cast_id]
  exact Nat.le_of_lt_succ h

lemma three_count (F : Family n) (unif : ∀ a ∈ F, a.card = r)
    (free : ¬ HasMatching F 3) (hr : 0 < r) (hn : 3*r = n) :
    3 * F.card ≤ 2 * n.choose r := by
  let G := Equiv.Perm (Fin n)
  let m := Fintype.card G
  let B (i : Fin 3) := bunch hn i
  have step (σ : G) : ∑ i, bit F ((B i).map σ.toEmbedding) ≤ 2 := by
    apply at_most_two F free
    · intro i j ne
      exact (disjoint_map σ.toEmbedding).mpr (bdis hn ne)
    · intro i
      apply card_pos.mp
      rw [card_map,bsize]
      exact hr
  have lim : 3 * visits F (B 0) ≤ m * 2 := by
    have same : ∀ i ∈ (univ : Finset (Fin 3)), visits F (B i) = visits F (B 0) :=
      fun i _ => visits_eq F ((bsize hn i).trans (bsize hn 0).symm)
    have sz : (univ : Finset (Fin 3)).card = 3 := by simp
    calc
      _ = ∑ i, visits F (B i) := by rw [sum_const_nat same,sz]
      _ = ∑ σ : G, ∑ i, bit F ((B i).map σ.toEmbedding) := by unfold visits;rw [sum_comm]
      _ ≤ ∑ _ : G, (2:ℕ) := sum_le_sum fun σ _ => step σ
      _ = m * 2 := by simp [m]
  have tot : n.choose r * visits F (B 0) = m * F.card := total_visits F unif (bsize hn 0)
  apply Nat.le_of_mul_le_mul_left (c := m) _ (show 0 < m from Fintype.card_pos)
  calc
    m * (3 * F.card) = 3 * (m * F.card) := by ac_rfl
    _ = n.choose r * (3 * visits F (B 0)) := by rw [← tot];ac_rfl
    _ ≤ n.choose r * (m * 2) := Nat.mul_le_mul_left _ lim
    _ = m * (2 * n.choose r) := by ac_rfl

theorem kleitman (hr : 0 < r) (hn : 3*r = n) : Sharp n r ((n-1).choose r) := by
  refine ⟨?_,lowerClique _ (by omega) (by omega)⟩
  intro F unif free
  have h := three_count F unif free hr hn
  have fact := Nat.choose_mul_succ_eq (n-1) r
  rw [show n-1+1 = n by omega,show n-r = 2*r by omega] at fact
  have eq : r * (3 * (n-1).choose r) = r * (2 * n.choose r) := by
    calc
      _ = (n-1).choose r * (3*r) := by ac_rfl
      _ = n.choose r * (2*r) := by rw [hn,fact]
      _ = _ := by ac_rfl
  have p := Nat.eq_of_mul_eq_mul_left hr eq
  omega

#print axioms kleitman
end Three
