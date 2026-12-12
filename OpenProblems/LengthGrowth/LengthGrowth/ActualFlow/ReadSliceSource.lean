import LengthGrowth.ActualFlow.ReadSliceLower
import LengthGrowth.ActualFlow.ReadPrincipal

/-! On each reconstructed spatial slice the only possibly discontinuous
term in the interior is a scalar multiple of the fourth derivative.
Its square integrability suffices without quantitative coefficient bounds. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter

set_option maxHeartbeats 900000

variable {a : Profile} {L b : ℝ} {v : ℝ → ℝ}

theorem SliceTwo.source_decomposition (h : SliceTwo L v) (a : Profile)
    (hl : 2 ≤ L) (hb : |b| ≤ 1/2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x ∈ Ioo 0 L,
      scaleSource a L b v x = f x - ((stretch L b)⁻¹^4 - 1)*iteratedDeriv 4 v x := by
  have hL : 1 ≤ L := by linarith
  have hp : 1 ≤ L+b := by linarith [(abs_le.mp hb).1]
  let m := stretch L b
  have hm : 0 < m := stretch_pos hL hb
  let u := truncated a (L+b) - a.k
  have hu : ContDiff ℝ 4 u := (contDiff_infty.mp (truncated_smooth a (L+b)) 4).sub
    (contDiff_infty.mp a.smooth.1 4)
  have ht := SliceTwo.smooth (m*L) (hu.of_le (by norm_num : (2:WithTop ENat) ≤ 4))
  have hd := h.dilate hm
  obtain ⟨j,hj,ej⟩ := ht.lower a
  obtain ⟨p,hp',ep⟩ := hd.lower a
  obtain ⟨r,hr,er⟩ := h.lower a
  obtain ⟨q,hq,eq⟩ := h.far a.w
  obtain ⟨n,hn,en⟩ := (ht.add hd).remainder a
  let g := driftEnd a L b v
  let f (x : ℝ) :=
    (j (m*x) - iteratedDeriv 4 u (m*x)) +
    (p (m*x) - (q x + core L x * (r x - q x))) + n (m*x) +
    g * rate (L+b) 1 (4*(m*x)) * (a.k (m*x) - 1) + endRate L b a.w g x * deriv v x
  refine ⟨f,?_,?_⟩
  · have hu₄ := hu.continuous_iteratedDeriv' 4
    have hv : Continuous (deriv v) :=
      h.one.slope.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id')
    have hk := a.smooth.1.continuous
    have hc := (core_smooth L).continuous
    have hrate : Continuous (rate (L+b) 1) :=
      (rate_cont (L := fun _ => L+b) continuous_const (fun _ => hp) 1).comp
        ((continuous_const (y := (0:ℝ))).prodMk continuous_id')
    have he : Continuous (endRate L b a.w g) := by unfold endRate stretchRate; fun_prop
    unfold f
    fun_prop
  · intro x hx
    have hy : m*x ∈ Ioo 0 (m*L) := ⟨mul_pos hm hx.1, mul_lt_mul_of_pos_left hx.2 hm⟩
    have e : linearized a.k u (m*x) = j (m*x) - iteratedDeriv 4 u (m*x) := by
      rw [← ej hy,readLinear,add_sub_cancel_right]
    rw [scaleSource, readGap_eq a hL hb, readGap]
    change linearized a.k u (m*x) + (readLinear a.k (physical m v) (m*x) -
        (readFar a.w v x + core L x * (readLinear a.k v x - readFar a.w v x)) -
        (m⁻¹^4-1) * iteratedDeriv 4 v x) + bNonlin a.k (u + physical m v) (m*x) +
        g * rate (L+b) 1 (4*(m*x)) * (a.k (m*x) - 1) + endRate L b a.w g x * deriv v x =
      f x - (m⁻¹^4-1) * iteratedDeriv 4 v x
    rw [e,ep hy,er hx,eq hx,en hy]
    unfold f
    ring

theorem SliceTwo.source_mem (h : SliceTwo L v) (a : Profile)
    (hl : 2 ≤ L) (hb : |b| ≤ 1/2)
    (h₄ : MemLp (iteratedDeriv 4 v) 2 (endMeasure L)) :
    MemLp (scaleSource a L b v) 2 (endMeasure L) := by
  obtain ⟨f,hf,he⟩ := h.source_decomposition a hl hb
  refine ((read_mem hf L).sub (h₄.const_mul ((stretch L b)⁻¹^4 - 1))).ae_eq ?_
  rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (he x hx).symm

namespace ReadFamily

variable {R D η K M N J ρ F T : ℝ} (S : ReadFamily a R D η K M N J ρ F T)

theorem source_mem {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, MemLp (S.source g t) 2 (endMeasure (lengthAt R a.w t)) := by
  have hj := S.init.P.pathJet_identify S.init.modes S.domain.long S.domain.ready.speed.le g
  filter_upwards [(S.spatial g).space,hj] with t ht he
  refine ht.two.source_mem a (S.domain.ready.long t) ((S.law hg).small t) ?_
  exact ht.mem.ae_eq (he.mono fun _ hx => hx 4)

end ReadFamily

#print axioms SliceTwo.source_decomposition
#print axioms SliceTwo.source_mem
#print axioms ReadFamily.source_mem

end LengthGrowth.RotatingFront.Rows.Join
