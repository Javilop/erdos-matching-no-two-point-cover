import TinyHM
import Censo
open Finset Erdos1020Proof
namespace Three.FK
variable {n r b : ℕ}

noncomputable def restricted (n r : ℕ) :=
  Hypergraph.extremalNumber n r (fun F => ¬ F.HasHypergraphMatching 3 ∧
    ∀ C : Finset (Fin n), C.card ≤ 2 → ∃ A ∈ F, Disjoint A C)

lemma cover_iff (F : Family n) :
    LargeCover F ↔ ∀ C : Finset (Fin n), C.card ≤ 2 → ∃ A ∈ F, Disjoint A C := by
  unfold LargeCover Hits
  simp only [not_forall, not_not, exists_prop]

lemma restricted_general (h : NontrivialValue n r b) (P : Family n → Prop)
    (eq : ∀ F, P F ↔ ¬ F.HasHypergraphMatching 3 ∧ LargeCover F) :
    Hypergraph.extremalNumber n r P = b := by
  classical
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨sub,hp⟩ := mem_filter.mp hF
    obtain ⟨free,hc⟩ := (eq F).mp hp
    apply h.1 F _ hc
    exact ⟨fun a ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2,free⟩
  · obtain ⟨F,L,hc,sz⟩ := h.2
    rw [← sz]
    apply Finset.le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,L.unif a ha⟩),(eq F).mpr ⟨L.free,hc⟩⟩

lemma restricted_of_value (h : NontrivialValue n r b) : restricted n r = b :=
  restricted_general h _ (fun F => and_congr Iff.rfl (cover_iff F).symm)

open Three.Low

theorem sharp (a : Anchors) (hr : 2 ≤ r) (hn : 3*r ≤ n) :
    restricted n r = if n=3*r then (n-1).choose r else if n < start r then
      n.choose r - ((n-5).choose r + 5 * (n-5).choose (r-1))
      else n.choose r - (n-2).choose r + 1 - (n-r-2).choose (r-1) := by
  rw [show n-r-2=n-(r+2) by omega]
  exact restricted_of_value (value a hr hn)

theorem representation (a : Anchors) (hr : 4 ≤ r) (hn : start r ≤ n)
    (F : Family n) :
    (Legal F r ∧ LargeCover F ∧ F.card = restricted n r) ↔ Mixed F r := by
  rw [restricted_of_value (final_value a (by omega) hn)]
  exact final_models a hr hn F

theorem count (a : Anchors) (hr : 4 ≤ r) (hn : start r ≤ n) :
    (peak n r).card = n*((n-1)*(n-2).choose r) :=
  census_peak (by omega) ((start_bound (by omega)).trans hn) (final_models a hr hn)

#print axioms sharp
#print axioms representation
#print axioms count
end Three.FK
