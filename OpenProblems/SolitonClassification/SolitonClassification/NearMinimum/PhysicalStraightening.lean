import SolitonClassification.NearMinimum.BoundedMark

/-! # Rigidity of the physical flow at radial zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem inside (s : ℝ) :
    ∀ᶠ u in focus s, y u.1+u.2 ∈ core (P u.1) := by
  have h := g.center_limit.comp (tendsto_fst (g:=𝓝 s))
  have l := g.short.length.comp (tendsto_fst (g:=𝓝 s))
  have k := g.small.high.comp (tendsto_fst (g:=𝓝 s))
  have m := h.add (tendsto_snd.div_atTop k)
  rw [add_zero] at m
  simp only [Function.comp_def] at m l
  filter_upwards [m.eventually_const_lt anchor_lt,
    m.eventually_lt (l.sub_const anchor) middle_lt] with u a b
  rw [←in_slow,mem_Icc,atSlow,add_sub_right_comm,add_div]
  exact ⟨a.le,b.le⟩

theorem tangent (s : ℝ) :
    Tendsto (fun u => (P u.1).T (y u.1+u.2)) (focus s) (𝓝 (-W 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε i
  filter_upwards [g.inside s,tendsto_fst.eventually (return_uniform g.small g.short i)]
    with u h b
  exact b _ h

theorem evolution (h : Tendsto (fun n => jet (P n) (y n)) atTop (𝓝 v)) (s : ℝ) :
    Tendsto (fun u => jet (P u.1) (y u.1+u.2)) (focus s) (𝓝 (travel 1 0 v s)) := by
  have b := (g.short.dil.prodMk_nhds (g.short.vanish.prodMk_nhds h)).comp
    (tendsto_fst (g:=𝓝 s))
  have c := (travel_c.tendsto _).comp (b.prodMk_nhds tendsto_snd)
  simp only [Function.comp_def] at c
  simp only [jet_shift]
  exact c

end MarkedReturn

end

/-! ## Rigidity of a translated limit whose tangent is constant -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

theorem flat (u : ∀ s, travel 1 0 v s 0=0) (l : v 3=0) : v=0 := by
  let z := travel 1 0 v
  have d : Solves (driven 1 (1*0)) z := by rw [mul_zero];exact travel_d _ _ _
  have w : ∀ s, z s 1=0 := by
    intro s
    have h := Frame.dk d s
    rw [show (fun x => z x 0)=fun _ => (0:ℝ) from funext u] at h
    exact h.unique (hasDerivAt_const _ _)
  have t := Frame.dv d 0
  rw [show (fun x => z x 1)=fun _ => (0:ℝ) from funext w] at t
  have r := t.unique (hasDerivAt_const _ _)
  have a := u 0
  have b := w 0
  simp only [z,travel_zero] at a b r
  have c : v 2=0 := by rw [a] at r;linarith only [r]
  funext i
  fin_cases i <;> simp [a,b,c,l]

theorem MarkedReturn.flat_limit (g : MarkedReturn P Y W y)
    (h : Tendsto (fun n => jet (P n) (y n)) atTop (𝓝 v)) : v=0 := by
  refine flat (fun s => ?_) ?_
  · have k := (((g.evolution h s).apply_nhds 0).ofReal).mul
      ((g.tangent s).const_mul Complex.I)
    have b : ∀ x, Tendsto (fun n => (P n).T (y n+x)) atTop (𝓝 (-W 0)) := by
      intro x
      have i := (g.tangent x).comp (at_focus x)
      simp only [Function.comp_def] at i
      exact i
    have u := derivative_limit (F:=fun _ => -W 0) (f:=fun n x => (P n).T (y n+x))
      (x:=s) b (Eventually.of_forall fun q => ?_) k
    · have r := u.unique (hasDerivAt_const _ _)
      have n : -W 0≠0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (g.short.peak.trans_ne one_ne_zero))
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp r).resolve_right
        (mul_ne_zero Complex.I_ne_zero n))
    apply (((P q.1).c.lowBendingCurve.tangent_deriv _).scomp _
      ((hasDerivAt_id' q.2).const_add (y q.1))).congr_deriv
    rw [one_smul]
    rfl
  have k := h.apply_nhds 3
  have m : ∀ n, jet (P n) (y n) 3=0 := fun n => (g.mark n).2
  simp only [m] at k
  exact tendsto_nhds_unique k tendsto_const_nhds

end

/-! ## Physical data vanish and every central zero is crossed in the positive direction -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

def rate (p : Profile) (s : ℝ) := p.a-p.c.k s*p.orbit.F s

theorem rate_eq (p : Profile) (s : ℝ) : HasDerivAt p.orbit.G (rate p s) s :=
  p.orbit.dG s

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem jet_zero : Tendsto (fun n => jet (P n) (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  by_contra h
  rw [not_eventually] at h
  obtain ⟨M,k⟩ := g.compact
  obtain ⟨u,i,b⟩ := frequently_iff_seq_forall.mp (k.and_frequently h)
  obtain ⟨v,_,j,l,w⟩ := (isCompact_closedBall (0:Vector4) M).tendsto_subseq
    (x:=fun n => jet (P (u n)) (y (u n))) (fun n => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (b n).1)
  have a := (g.sub (i.comp l.tendsto_atTop)).flat_limit w
  rw [a] at w
  obtain ⟨n,r⟩ := (Metric.tendsto_nhds.mp w ε e).exists
  exact (b (j n)).2 r

theorem position_zero : Tendsto (fun n => (P n).X (y n)) atTop (𝓝 0) := by
  have a : Continuous (fun v : Vector4 => ‖loadVector v‖) := by unfold loadVector;fun_prop
  have b := (a.tendsto 0).comp g.jet_zero
  simp only [Function.comp_def,load_size,show loadVector 0=0 from by simp [loadVector],
    norm_zero] at b
  have k := g.test.gen.norm
  rw [norm_one] at k
  have i := b.div k one_ne_zero
  rw [zero_div] at i
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact i.congr' ((k.eventually_ne one_ne_zero).mono fun _ m => mul_div_cancel_left₀ _ m)

theorem crossing : Tendsto (fun n => rate (P n) (y n)) atTop (𝓝 1) := by
  have k := g.short.dil.add ((g.jet_zero.apply_nhds 0).mul (g.jet_zero.apply_nhds 2))
  simp only [Pi.zero_apply,mul_zero,add_zero] at k
  apply k.congr
  intro n
  rw [jet_eq,rate]
  simp [sub_eq_add_neg]
end MarkedReturn

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.inside
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.tangent
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.evolution
#print axioms ClosedSimilarity.Limits.NearMinimum.flat
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.flat_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.rate_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.jet_zero
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.position_zero
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.crossing
