import LengthGrowth.ActualFlow.ReadLow

/-! Weighted estimates on each of the two continuous path components.
The difference estimate is valid even at the initial trace. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}


structure ReadBounds (R M N ω η : ℝ) (w v : ℝ → ℝ) : Prop where
  modes : Modes R M N ω η w v
  long : 1 ≤ R
  forward : 0 ≤ ω
  slow : η ≤ 1/8
  mass : 0 ≤ M
  circle : 0 ≤ N

def readFactor (M N C : ℝ) := 1 + (M+(1+|C|)*N)
def readCost (K M N C : ℝ) := 4*K * readFactor M N C

theorem ReadBounds.positive {ω : ℝ} (h : ReadBounds R M N ω η w v) (C : ℝ) :
    0 < readFactor M N C := by
  have hm := h.mass
  have hn := h.circle
  unfold readFactor
  positivity

private theorem combine_norm {f : ℝ → ℝ} {t : ℝ}
    (h : ReadBounds R M N a.w η w v) (ht : 0 ≤ t)
    (C : ℝ) (z : Targets) (i : Fin 2) (hf : Continuous f)
    {X Y A : ℝ} (hb : endNorm (lengthAt R a.w t) f ≤ X)
    (hy : 0 ≤ Y) (he : Y + X + ‖z‖ / Real.sqrt R ≤ A) :
    endNorm (lengthAt R a.w t) (fun x => Real.exp (-η*t)*f x +
      modeJet R a.w C w v z i.val t x) ≤
        readFactor M N C * A * Real.exp (-η*t) := by
  have hd := (Real.exp_pos (-η*t)).le
  have hm := h.modes.mode_bound h.long h.forward h.slow h.mass h.circle C z ht i.val (by omega)
  have hc := (h.modes.mode_cont C z i.val (by omega)).uncurry_left t
  have hx := (endNorm_nonneg _ _).trans hb
  have hz : 0 ≤ ‖z‖ / Real.sqrt R := by positivity
  have hj : 0 ≤ M+(1+|C|)*N := by have := h.mass; have := h.circle; positivity
  refine (read_scale_add hd hf hc).trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (hb.trans (by linarith : X ≤ A)) hd) hm) ?_)
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show ‖z‖ / Real.sqrt R ≤ A by linarith) hj) hd
  unfold readFactor
  linarith

namespace Response

variable (P : Response a R η C K ρ k w v)

theorem path_bound (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    endNorm (lengthAt R a.w t) (P.path g i t) ≤
      readFactor M N C * (2*K*(‖g‖ + |position R k| / Real.sqrt R)) * Real.exp (-η*t) :=
  combine_norm h ht C (P.z g) i (readLow_cont _ _ _)
    ((P.read_all h.long h.forward g ht).norm i) (norm_nonneg _) (P.bound g hg t)

theorem path_difference (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    endNorm (lengthAt R a.w t) (P.path g i t - P.path j i t) ≤
      readFactor M N C * (2*K*‖g-j‖) * Real.exp (-η*t) := by
  let L := lengthAt R a.w t
  have eq : P.path g i t - P.path j i t = fun x =>
      Real.exp (-η*t)*(readLow L (P.U g t) i - readLow L (P.U j t) i) x +
        modeJet R a.w C w v (P.z g-P.z j) i.val t x := by
    funext x
    simp only [mode_sub,Pi.sub_apply,path,L]
    ring
  rw [eq]
  exact combine_norm h ht C (P.z g - P.z j) i
    ((readLow_cont _ _ _).sub (readLow_cont _ _ _))
    ((P.read_all h.long h.forward g ht).norm_sub (P.read_all h.long h.forward j ht) i)
    (norm_nonneg _) (P.lip g j hg hj t)

theorem path_size (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) {t : ℝ} (ht : 0 ≤ t) :
    endNorm (lengthAt R a.w t) (P.path g 0 t) + endNorm (lengthAt R a.w t) (P.path g 1 t) ≤
      readCost K M N C * (‖g‖ + |position R k| / Real.sqrt R) * Real.exp (-η*t) := by
  exact (add_le_add (P.path_bound h g hg ht 0) (P.path_bound h g hg ht 1)).trans_eq
    (by unfold readCost; ring)

theorem path_lip (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j) {t : ℝ} (ht : 0 ≤ t) :
    endNorm (lengthAt R a.w t) (P.path g 0 t - P.path j 0 t) +
    endNorm (lengthAt R a.w t) (P.path g 1 t - P.path j 1 t) ≤
      readCost K M N C * ‖g-j‖ * Real.exp (-η*t) := by
  exact (add_le_add (P.path_difference h g j hg hj ht 0)
    (P.path_difference h g j hg hj ht 1)).trans_eq (by unfold readCost; ring)

end Response

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_size
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_lip
