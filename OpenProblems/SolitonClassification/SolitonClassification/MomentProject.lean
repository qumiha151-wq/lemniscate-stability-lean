import SolitonClassification.MomentInstant
import SolitonClassification.MomentAlign

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

variable {c : ClosedUnitFrenetCurve} {t : ℕ → ℝ} {Y : Sequence} {V : ℝ → ℂ}
  {a b : ℕ → ℂ} {d : Packet}

def residual (s x : ℂ) (D : Packet) := D.1 • x - (D.2.1*s+D.2.2)

theorem residual_rate (h : Instant c t Y V)
    (u : Tendsto (direction t a b) atTop (𝓝 d)) (s : ℝ) :
    Tendsto (fun n => residual (pos c s) ((t n)⁻¹ • (Y n s-pos c s)) (direction t a b n))
      atTop (𝓝 (residual (pos c s) (V s) d)) := by
  have f : Continuous (fun v : Packet × ℂ => residual (pos c s) v.2 v.1) := by
    unfold residual
    fun_prop
  exact f.continuousAt.tendsto.comp (u.prodMk_nhds (h.rate s))

theorem project_slope (h : Instant c t Y V)
    (w : Copies (Set.range (pos c)) Y a b)
    (A : Tendsto a atTop (𝓝 1)) (B : Tendsto b atTop (𝓝 0))
    (u : Tendsto (direction t a b) atTop (𝓝 d)) {s : ℝ} (g : RegularFibre c s) :
    det (tangent c s) (residual (pos c s) (V s) d) = 0 := by
  obtain ⟨y,r,e⟩ := w.push s
  choose z p q using fun n => compact_parameters (pos_periodic c) c.period_pos (r n)
  have X (n) : Y n s=a n*pos c (z n)+b n := by rw [q,e]
  obtain ⟨x,_,φ,m,l⟩ := isCompact_Icc.tendsto_subseq p
  have a1 := A.comp m.tendsto_atTop
  have b0 := B.comp m.tendsto_atTop
  have E : pos c x=pos c s := by
    have D := (a1.mul ((pos_cont c).continuousAt.tendsto.comp l)).add b0
    rw [one_mul,add_zero] at D
    apply tendsto_nhds_unique D
    exact ((h.toClose.point s).comp m.tendsto_atTop).congr'
      (Eventually.of_forall fun n => X (φ n))
  apply chord_limit g E l a1 ((residual_rate h u s).comp m.tendsto_atTop)
  intro n
  exact chord (h.positive (φ n)) E (X (φ n)) ‖data t a b (φ n)‖⁻¹

theorem extend_slope (h : Instant c t Y V)
    (w : Copies (Set.range (pos c)) Y a b)
    (A : Tendsto a atTop (𝓝 1)) (B : Tendsto b atTop (𝓝 0))
    (u : Tendsto (direction t a b) atTop (𝓝 d)) :
    ∀ s, det (tangent c s) (d.2.1*pos c s+d.2.2)= -d.1*c.force s := by
  have l : Continuous (fun s => det (tangent c s) (d.2.1*pos c s+d.2.2)) :=
    det_cont.comp ((tangent_cont c).prodMk
      ((continuous_const.mul (pos_cont c)).add continuous_const))
  have r : Continuous (fun s => -d.1*c.force s) := continuous_const.mul c.continuous_force
  intro s
  refine closure_minimal (s:={x | RegularFibre c x}) ?_ (isClosed_eq l r) (generic_dense c s)
  intro x gx
  change det (tangent c x) (d.2.1*pos c x+d.2.2)= -d.1*c.force x
  have e := project_slope h w A B u (s:=x) gx
  have k := h.motion x
  unfold residual at e
  rw [Complex.real_smul] at e
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul] at e k ⊢
  linear_combination -e + d.1*k

theorem tangent_law (h : Instant c t Y V)
    {K : Set ℂ} (k : IsCompact K) (p : K.Nontrivial) (w : Copies K Y a b) :
    ∃ d : Packet, ‖d‖=1 ∧
      ∀ s, det (tangent c s) (d.2.1*pos c s+d.2.2) = -d.1*c.force s := by
  obtain ⟨φ,x,y,m,A,B,g⟩ := align w h.toClose k p
  have z := h.subseq m
  obtain ⟨ψ,d,f,r,tend⟩ := direction_subseq z.positive x y
  exact ⟨d,r,extend_slope (z.subseq f) (g.subseq ψ)
    (A.comp f.tendsto_atTop) (B.comp f.tendsto_atTop) tend⟩

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.project_slope
#print axioms ClosedSimilarity.ShapeMoments.Images.extend_slope
#print axioms ClosedSimilarity.ShapeMoments.Images.tangent_law
