import Migration.CrossRawMatrix226
import Migration.FourierSpectrum170to226
import Migration.FourierSpectrum220
import Migration.FourierSpectrum221
import Migration.FourierSpectrum222
import Migration.FourierSpectrum223
import Migration.FourierSpectrum224
import Migration.FourierSpectrum225

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Verified220to226
open SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def verified : List CertifiedSource := SourceBatch170to226.sources.drop 50

theorem verified_list : verified=[source220,source221,source222,source223,source224,source225,source226] := by rfl

theorem weights (s : CertifiedSource) (hs : s∈verified) : ResidualWeights s := by
  rw [verified_list] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Source220.residual_weights
  · exact Source221.residual_weights
  · exact Source222.residual_weights
  · exact Source223.residual_weights
  · exact Source224.residual_weights
  · exact Source225.residual_weights
  · exact ⟨CrossRaw.Concrete.actual_top_weight,CrossRaw.Concrete.actual_low_weight,CrossRaw.Concrete.actual_cross_weight⟩

theorem gap_floor (s : CertifiedSource) (hs : s∈verified) :
    (-4263508153:ℝ)/10^12 ≤ 1/40-(s.row.charge:ℝ)/MixedCertificate.scale := by
  rw [verified_list] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · calc
      _ ≤ (3349977617:ℝ)/10^12 := by norm_num
      _ = _ := Source220.margin_value.symm
  · calc
      _ ≤ (23803213624:ℝ)/10^12 := by norm_num
      _ = _ := Source221.margin_value.symm
  · calc
      _ ≤ (21337779418:ℝ)/10^12 := by norm_num
      _ = _ := Source222.margin_value.symm
  · calc
      _ ≤ (-4263508153:ℝ)/10^12 := by norm_num
      _ = _ := Source223.margin_value.symm
  · calc
      _ ≤ (20100937703:ℝ)/10^12 := by norm_num
      _ = _ := Source224.margin_value.symm
  · calc
      _ ≤ (24400699379:ℝ)/10^12 := by norm_num
      _ = _ := Source225.margin_value.symm
  · calc
      _ ≤ (24520525891:ℝ)/10^12 := by norm_num
      _ = _ := CrossRaw.Concrete.source226_margin_value.symm

theorem matrix (s : CertifiedSource) (hs : s∈verified) (t x u v : ℝ) :
    let a:=fun k=>(s.arrays.value k t x).actual
    (-4263508153:ℝ)/10^12*(u^2+v^2) ≤ riccati00 (a .v) (a .w) (a .j) (a .dc) (a .b)*u^2+
      2*riccati01 (a .db) (a .c) (a .b) (a .a)*u*v+riccati11 (a .v) (a .da) (a .b) (a .a)*v^2 := by
  have initial : s∈SourceBatch170to226.sources := List.mem_of_mem_drop (show s∈SourceBatch170to226.sources.drop _ from hs)
  have h:=s.real_matrix (List.all_eq_true.mp SourceBatch170to226.all_zero s initial) (weights s hs) t x
  exact (mul_le_mul_of_nonneg_right (gap_floor s hs) (by positivity)).trans (riccati_margin h.1 h.2)

theorem periodic_bound (s : CertifiedSource) (hs : s∈verified)
    (t : ℝ) (z z₁ z₂ : ℝ→ℝ) (dz : ∀y,HasDerivAt z (z₁ y) y)
    (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..s.arrays.period,squareForm 0 (s.arrays.spatial .v t y) (s.arrays.spatial .w t y)
      (s.arrays.spatial .j t y) (z y) (z₁ y) (z₂ y)+
        (1/40-(s.row.charge:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2))≤∫y in (0:ℝ)..s.arrays.period,(z y)^2 :=
  SourceBatch170to226.registered_spectrum s (List.mem_of_mem_drop (show s∈SourceBatch170to226.sources.drop _ from hs))
    (weights s hs) t z z₁ z₂ dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input.Verified220to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Verified220to226.periodic_bound
