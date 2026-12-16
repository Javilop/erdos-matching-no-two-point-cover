import Primeros
import Lo7Menor2Close
import Lo8Menor2Close
import Lo10_fineMenor3Close
import Lo11_fineBaa3Close
import Lo11_fineBb3Close
import Lo12_fineBaa3Close
import Lo12_fineBb3Close
import Lo13Baa4Close
import Lo13Bb4Close
import Lo13_fineBab4Close
import Lo14Baa4Close
import Lo14Bab4Close
import Lo14Bb4Close
import Lo15Baa4Close
import Lo15Bab4Close
import Lo15Bb4Close
import Lo16Baa5Close
import Lo16Bb5Close
import Lo16_fineBab5Close
import Lo17Baa5Close
import Lo17Bab5Close
import Lo17Bb5Close

open Finset Erdos1020Proof
namespace Three.Low
set_option maxHeartbeats 2600000

theorem point7 {F : Family 7} (G : Game F 2) (W : Far F 2) : F.card < 11 := by
  have hw : score F ⟨139620257792,139620519936⟩ = 2^7 := supply G W (by rfl) (by decide +kernel)
  exact Lo7.Lo7Menor2.solve G hw
#print axioms point7

theorem point8 {F : Family 8} (G : Game F 2) (W : Far F 2) : F.card < 11 := by
  have hw : score F ⟨8935713280000,8935713542144⟩ = 2^8 := supply G W (by rfl) (by decide +kernel)
  exact Lo8.Lo8Menor2.solve G hw
#print axioms point8

theorem point10 {F : Family 10} (G : Game F 3) (W : Far F 3) : F.card < 61 := by
  have hw : score F ⟨54901024028626944,54901024028626944⟩ = 2^10 := supply G W (by rfl) (by decide +kernel)
  exact Lo10_fine.Lo10_fineMenor3.solve G hw
#print axioms point10

theorem point11 {F : Family 11} (G : Game F 3) (W : Far F 3) : F.card < 71 := by
  have hw : score F ⟨3513665537849167872,3513665537849167872⟩ = 2^11 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 3513665537832124416 with hx|hx
  · exact Lo11_fine.Lo11_fineBb3.solve G hw hx
  · exact Lo11_fine.Lo11_fineBaa3.solve G hx
#print axioms point11

theorem point12 {F : Family 12} (G : Game F 3) (W : Far F 3) : F.card < 81 := by
  have hw : score F ⟨224874594422363787264,224874594422363787264⟩ = 2^12 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 224874594422346743808 with hx|hx
  · exact Lo12_fine.Lo12_fineBb3.solve G hw hx
  · exact Lo12_fine.Lo12_fineBaa3.solve G hx
#print axioms point12

theorem point13 {F : Family 13} (G : Game F 4) (W : Far F 4) : F.card < 366 := by
  have hw : score F ⟨19189298724040641875968,19189298724041715617792⟩ = 2^13 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 19189298724040624832512 with hx|hx
  · exact Lo13.Lo13Bb4.solve G hw hx
  rcases score_one F 19189298719502958067712 with hy|hy
  · exact Lo13_fine.Lo13_fineBab4.solve G hx hy
  · exact Lo13.Lo13Baa4.solve G hy
#print axioms point13

theorem point14 {F : Family 14} (G : Game F 4) (W : Far F 4) : F.card < 456 := by
  have hw : score F ⟨1228115118338669816582144,1228115118338670890323968⟩ = 2^14 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 1228115118338669799538688 with hx|hx
  · exact Lo14.Lo14Bb4.solve G hw hx
  rcases score_one F 1228115118334132132773888 with hy|hy
  · exact Lo14.Lo14Bab4.solve G hx hy
  · exact Lo14.Lo14Baa4.solve G hy
#print axioms point14

theorem point15 {F : Family 15} (G : Game F 4) (W : Far F 4) : F.card < 567 := by
  have hw : score F ⟨78599367573674936997777408,78599367573674938071519232⟩ = 2^15 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 78599367573674936980733952 with hx|hx
  · exact Lo15.Lo15Bb4.solve G hw hx
  rcases score_one F 78599367573670399313969152 with hy|hy
  · exact Lo15.Lo15Bab4.solve G hx hy
  · exact Lo15.Lo15Baa4.solve G hy
#print axioms point15

theorem point16 {F : Family 16} (G : Game F 5) (W : Far F 5) : F.card < 2257 := by
  have hw : score F ⟨6287949405893994977279086592,6287949405893995045998563328⟩ = 2^16 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 6287949405893994976188301312 with hx|hx
  · exact Lo16.Lo16Bb5.solve G hw hx
  rcases score_one F 6287949405893704565498314752 with hy|hy
  · exact Lo16_fine.Lo16_fineBab5.solve G hx hy
  · exact Lo16.Lo16Baa5.solve G hy
#print axioms point16

theorem point17 {F : Family 17} (G : Game F 5) (W : Far F 5) : F.card < 2976 := by
  have hw : score F ⟨402428761977215682944998838272,402428761977215683013718315008⟩ = 2^17 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 402428761977215682943908052992 with hx|hx
  · exact Lo17.Lo17Bb5.solve G hw hx
  rcases score_one F 402428761977215392533218066432 with hy|hy
  · exact Lo17.Lo17Bab5.solve G hx hy
  · exact Lo17.Lo17Baa5.solve G hy
#print axioms point17
end Three.Low
