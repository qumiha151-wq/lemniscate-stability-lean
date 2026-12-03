import SolitonClassification.ThreeQuarterBarrier
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.ThreeQuarter

def equilibrium (c : ℝ) : State := ![c,0,-1/c,0]

private theorem flatDeriv {f : ℝ→ℝ} {a b s g t : ℝ} (hs : s∈Ioo a b)
    (d : HasDerivAt f g s) (h : ∀s∈Ioo a b,f s=t) : g=0 := by
  have eq : f =ᶠ[𝓝 s] fun _=>t := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx using h x hx
  exact d.unique ((hasDerivAt_const s t).congr_of_eventuallyEq eq)

theorem point_continuous {b L : ℝ} (u : PeriodicSupportProfile 1 b L) : Continuous (point u) := by
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact u.continuous_k | exact u.continuous_v | exact u.continuous_p | exact u.continuous_q

theorem flat_segment {b L c l r A : ℝ} (u : PeriodicSupportProfile 1 b L) (hc : c^4=2) (lr : l<r)
    (side : ∀s∈Ioo l r,-(3/4)≤u.k s/c) (level : ∀s∈Ioo l r,potential b c (point u s)=A) :
    ∀s∈Icc l r,point u s=equilibrium c := by
  have nz : c≠0 := by rintro rfl;norm_num at hc
  have roots (s:ℝ) (hs : s∈Ioo l r) := dissipation_zero (side s hs)
    (flatDeriv hs (potential_derivative u hc s) level)
  have zeroV (s:ℝ) (hs : s∈Ioo l r) : u.v s=0 := by
    let f:=fun t=>u.k t/c
    have eq : f =ᶠ[𝓝 s] fun _=>f s := by
      rcases (roots s hs).2 with ha|ha
      · have ne : f s≠ -(3/4) := by dsimp [f];rw [ha];norm_num
        filter_upwards [Ioo_mem_nhds hs.1 hs.2, (u.continuous_k.div_const c).continuousAt.eventually_ne ne] with t ht tn
        exact ((roots t ht).2.resolve_right tn).trans ha.symm
      · have ne : f s≠1 := by dsimp [f];rw [ha];norm_num
        filter_upwards [Ioo_mem_nhds hs.1 hs.2, (u.continuous_k.div_const c).continuousAt.eventually_ne ne] with t ht tn
        exact ((roots t ht).2.resolve_left tn).trans ha.symm
    have hh:=((u.dk s).div_const c).unique ((hasDerivAt_const s (f s)).congr_of_eventuallyEq eq)
    exact (div_eq_zero_iff.mp hh).resolve_right nz
  have kc (s:ℝ) (hs : s∈Ioo l r) : u.k s=c := by
    have zv:=flatDeriv hs (u.dv s) zeroV
    obtain ⟨y,one|neg⟩:=roots s hs
    · exact (div_eq_one_iff_eq nz).mp one
    · have k : u.k s= -(3/4)*c := (div_eq_iff nz).mp neg
      rw [neg] at y
      dsimp [PeriodicSupportProfile.force] at y
      rw [k] at zv
      nlinarith [congrArg (fun t:ℝ=>c*t) zv]
  have PQ (s:ℝ) (hs : s∈Ioo l r) : u.p s+b*u.q s= -1/c := by
    have y:=(roots s hs).1
    rw [kc s hs,div_self nz] at y
    dsimp [PeriodicSupportProfile.force] at y
    apply (eq_div_iff nz).mpr
    nlinarith
  have inside (s:ℝ) (hs : s∈Ioo l r) : point u s=equilibrium c := by
    have slope:=flatDeriv hs ((u.dp s).add ((u.dq s).const_mul b)) PQ
    rw [kc s hs] at slope
    have pair:=(eq_div_iff nz).mp (PQ s hs)
    have hm : c*(1+b^2)*u.q s=0 := by
      linear_combination -slope+b*pair
    have qn := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero nz (by positivity))
    have pn:=PQ s hs
    rw [qn,mul_zero,add_zero] at pn
    funext i
    fin_cases i <;> first | exact kc s hs | exact zeroV s hs | exact pn | exact qn
  have closed : IsClosed {s | point u s=equilibrium c} := isClosed_eq (point_continuous u) continuous_const
  have ext:=closure_minimal (show Ioo l r⊆{s | point u s=equilibrium c} from fun s hs=>inside s hs) closed
  rw [closure_Ioo lr.ne] at ext
  exact fun _ hs=>ext hs

theorem monotone_on_halfspace {b L c : ℝ} (u : PeriodicSupportProfile 1 b L) (hc : c^4=2)
    (side : ∀s,-(3/4)≤u.k s/c) : Monotone (fun s=>potential b c (point u s)) := by
  apply monotone_of_deriv_nonneg (fun t=>(potential_derivative u hc t).differentiableAt)
  intro t
  rw [(potential_derivative u hc t).deriv]
  exact dissipation_nonneg (side t) _

/-- Period zero in this support-data type imposes only the identity `f (s+0)=f s`.
Every point of the compact set has a two-sided actual support orbit staying in it. -/
theorem compact_physical_halfspace {K : Set State} (kc : IsCompact K) {b c : ℝ} (hc : c^4=2)
    (side : ∀w∈K,-(3/4)≤w 0/c) (complete : ∀w∈K,∃u : PeriodicSupportProfile 1 b 0,
      point u 0=w ∧ ∀t,point u t∈K) : ∀w∈K,w=equilibrium c := by
  intro w hw
  have cont : Continuous (potential b c) := by unfold potential;fun_prop
  obtain ⟨l,hl,lower⟩:=kc.exists_isMinOn ⟨w,hw⟩ cont.continuousOn
  obtain ⟨h,hh,upper⟩:=kc.exists_isMaxOn ⟨w,hw⟩ cont.continuousOn
  have mono {u : PeriodicSupportProfile 1 b 0} (stays : ∀t,point u t∈K) :=
    monotone_on_halfspace u hc (fun t=>side _ (stays t))
  obtain ⟨v,hv,sv⟩:=complete h hh
  have H : h=equilibrium c := by
    rw [←hv]
    apply flat_segment (A:=potential b c h) v hc (show (0:ℝ)<1 by norm_num) (fun t _=>side _ (sv t)) _ 0 (by norm_num)
    intro t ht
    have a : potential b c (point v t)≤potential b c h := upper (sv t)
    have g:=mono sv ht.1.le
    dsimp only at g
    rw [hv] at g
    exact le_antisymm a g
  obtain ⟨u,hu,su⟩:=complete l hl
  have L : l=equilibrium c := by
    rw [←hu]
    apply flat_segment (A:=potential b c l) u hc (show (-1:ℝ)<0 by norm_num) (fun t _=>side _ (su t)) _ 0 (by norm_num)
    intro t ht
    have a : potential b c l≤potential b c (point u t) := lower (su t)
    have g:=mono su ht.2.le
    dsimp only at g
    rw [hu] at g
    exact le_antisymm g a
  obtain ⟨z,zw,sz⟩:=complete w hw
  rw [←zw]
  apply flat_segment (A:=potential b c (equilibrium c)) z hc (show (0:ℝ)<1 by norm_num) (fun t _=>side _ (sz t)) _ 0 (by norm_num)
  intro t _
  have a : potential b c l≤potential b c (point z t) := lower (sz t)
  have g : potential b c (point z t)≤potential b c h := upper (sz t)
  exact le_antisymm (H ▸ g) (L ▸ a)

#print axioms flat_segment
#print axioms compact_physical_halfspace
end ClosedSimilarity.ThreeQuarter
