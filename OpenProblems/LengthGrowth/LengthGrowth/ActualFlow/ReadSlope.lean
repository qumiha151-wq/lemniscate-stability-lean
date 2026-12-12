import LengthGrowth.ActualFlow.ReadUpper
import LengthGrowth.ActualFlow.ReadPath

/-! The second derivative has an L² estimate on almost every time slice.
The slope estimate holds at every nonnegative time by continuity up to
the moving endpoint. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Corrector
set_option maxHeartbeats 750000

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

private theorem combine_second {f : ℝ → ℝ} {t : ℝ}
    (h : ReadBounds R M N a.w η w v) (ht : 0 ≤ t)
    (C : ℝ) (z : Targets) (hf : Continuous f)
    {X Y A : ℝ} (hb : endNorm (lengthAt R a.w t) f ≤ X)
    (hy : 0 ≤ Y) (he : Y + X + ‖z‖ / Real.sqrt R ≤ A) :
    endNorm (lengthAt R a.w t) (fun x => Real.exp (-η*t)*f x +
      modeJet R a.w C w v z 2 t x) ≤
        readFactor M N C * A * Real.exp (-η*t) := by
  have hd := (Real.exp_pos (-η*t)).le
  have hm := h.modes.mode_bound h.long h.forward h.slow h.mass h.circle C z ht 2 (by decide)
  have hc := (h.modes.mode_cont C z 2 (by decide)).uncurry_left t
  have hx := (endNorm_nonneg _ _).trans hb
  have hz : 0 ≤ ‖z‖ / Real.sqrt R := by positivity
  have hj : 0 ≤ M+(1+|C|)*N := by have := h.mass; have := h.circle; positivity
  refine (read_scale_add hd hf hc).trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (hb.trans (by linarith : X ≤ A)) hd) hm) ?_)
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show ‖z‖ / Real.sqrt R ≤ A by linarith) hj) hd
  unfold readFactor
  linarith

private theorem slope_every {L B : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hl : Continuous L) (hp : ∀ t, 0 ≤ L t)
    (hc : Continuous (Function.uncurry f)) (hb : Continuous B)
    (he : ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (L t), |f t x| ≤ B t)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (L t)) : |f t x| ≤ B t := by
  let m (s : ℝ) := min x (L s)
  have hm : Continuous m := continuous_const.min hl
  let F (s : ℝ) := max |f s (m s)| (B s)
  have hF : Continuous F := (hc.comp (continuous_id'.prodMk hm)).abs.max hb
  have hag : F =ᵐ[volume.restrict (Ici (0:ℝ))] B := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [he] with s hs
    exact max_eq_right (hs (m s) ⟨le_min hx.1 (hp s), min_le_right _ _⟩)
  have hu : Ici (0:ℝ) ⊆ closure (_root_.interior (Ici (0:ℝ))) := by rw [interior_Ici, closure_Ioi]
  have hh : F t = B t :=
    Measure.eqOn_of_ae_eq (μ := volume) hag hF.continuousOn hb.continuousOn hu ht
  simpa only [m, min_eq_left hx.2] using (show |f t (m t)| ≤ B t from
    (le_max_left _ _).trans_eq hh)

namespace Response

variable (P : Response a R η C K ρ k w v)

theorem upper_bound (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) :
    ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (P.upper g 0 t) ≤
      readFactor M N C * (2*K*(‖g‖ + |position R k| / Real.sqrt R)) * Real.exp (-η*t) := by
  filter_upwards [half_pos, (P.regular g).1.spatial.read (P.regular g).2.2] with t ht he
  exact combine_second h ht.le C (P.z g) (readValue_cont _ _)
    ((read_norm (P.U g t 2) he.2.1).trans (norm_le_pi_norm (P.U g t) 2))
    (norm_nonneg _) (P.bound g hg t)

theorem upper_difference (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j) :
    ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (P.upper g 0 t - P.upper j 0 t) ≤
      readFactor M N C * (2*K*‖g-j‖) * Real.exp (-η*t) := by
  filter_upwards [half_pos, (P.regular g).1.spatial.read (P.regular g).2.2,
    (P.regular j).1.spatial.read (P.regular j).2.2] with t ht he hd
  let L := lengthAt R a.w t
  have eq : P.upper g 0 t - P.upper j 0 t = fun x =>
      Real.exp (-η*t)*(readValue L ((P.Y g).1 4 t) - readValue L ((P.Y j).1 4 t)) x +
        modeJet R a.w C w v (P.z g-P.z j) 2 t x := by
    funext x
    simp only [mode_sub,Pi.sub_apply,upper,readLow,if_true,L,Fin.val_zero,Nat.zero_add]
    ring
  rw [eq]
  exact combine_second h ht.le C (P.z g - P.z j)
    ((readValue_cont _ _).sub (readValue_cont _ _))
    ((read_norm_diff _ _ he.2.1 hd.2.1).trans (norm_le_pi_norm (P.U g t - P.U j t) 2))
    (norm_nonneg _) (P.lip g j hg hj t)

theorem slope_point (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |P.path g 1 t x| ≤ readAmount R K M N C k g * Real.exp (-η*t) := by
  have hl (s : ℝ) := zero_le_one.trans (h.long.trans (length_min h.forward R s))
  refine slope_every (B := fun s => readAmount R K M N C k g * Real.exp (-η*s))
    (length_cont R a.w) hl (P.path_cont h.modes g 1) (by fun_prop) ?_ ht hx
  filter_upwards [half_pos, P.path_second h.modes g, P.upper_bound h g hg] with s hs he hu
  intro y hy
  exact (read_sobolev (hl s) ((P.path_cont h.modes g 1).uncurry_left s).continuousOn
    (P.upper_cont h.modes g 0 s).continuousOn he
    (Or.inr (P.path_ends h.modes h.long h.forward g hs.le).2) hy).trans
    ((add_le_add (P.path_bound h g hg hs.le 1) hu).trans_eq
      (by unfold readAmount readCost; ring))

theorem slope_point_lip (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |P.path g 1 t x - P.path j 1 t x| ≤ readCost K M N C * ‖g-j‖ * Real.exp (-η*t) := by
  have hl (s : ℝ) := zero_le_one.trans (h.long.trans (length_min h.forward R s))
  refine slope_every (B := fun s => readCost K M N C * ‖g-j‖ * Real.exp (-η*s))
    (f := fun s => P.path g 1 s - P.path j 1 s) (length_cont R a.w) hl
    ((P.path_cont h.modes g 1).sub (P.path_cont h.modes j 1)) (by fun_prop) ?_ ht hx
  filter_upwards [half_pos, P.path_second h.modes g, P.path_second h.modes j,
    P.upper_difference h g j hg hj] with s hs he hd hu
  intro y hy
  have hc := ((P.path_cont h.modes g 1).uncurry_left s).sub
    ((P.path_cont h.modes j 1).uncurry_left s)
  have hf := (P.upper_cont h.modes g 0 s).sub (P.upper_cont h.modes j 0 s)
  have hz : (P.path g 1 s - P.path j 1 s) (lengthAt R a.w s) = 0 := by
    rw [Pi.sub_apply,(P.path_ends h.modes h.long h.forward g hs.le).2,
      (P.path_ends h.modes h.long h.forward j hs.le).2,sub_zero]
  exact (read_sobolev (hl s) hc.continuousOn hf.continuousOn
    (fun r hr => (he r hr).sub (hd r hr)) (Or.inr hz) hy).trans
    ((add_le_add (P.path_difference h g j hg hj hs.le 1) hu).trans_eq
      (by unfold readCost; ring))

end Response
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.upper_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.upper_difference
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.slope_point
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.slope_point_lip
