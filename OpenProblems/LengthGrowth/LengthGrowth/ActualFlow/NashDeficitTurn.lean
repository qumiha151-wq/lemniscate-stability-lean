import LengthGrowth.ActualFlow.NashInitialTurn
import LengthGrowth.ActualFlow.NashDeficitCap
import LengthGrowth.ActualFlow.NashDeficitPeriodic

/-! A bound at each nonzero turning number from sign moments. The proof requires no
Fourier-mode condition on the curvature or the tangent. -/
noncomputable section
open LengthGrowth.NashConstants
section
open MeasureTheory
namespace LengthGrowth.BendingSublevel

/-- A dimensionless inequality for all real nonzero mean-zero periodic
C¹ functions. No curve or winding hypothesis is required. -/
theorem periodic_moment_deficit {L : ℝ} (lp : 0<L) {u v : ℝ→ℝ}
    (du : ∀ s, HasDerivAt u (v s) s) (cv : Continuous v)
    (pu : Function.Periodic u L) (pv : Function.Periodic v L)
    (avg : (∫ s in 0..L, u s)=0) (vp : 0<∫ s in 0..L, u s^2) :
    let V := ∫ s in 0..L, u s^2
    let Q := ∫ s in 0..L, v s^2
    let I₄ := ∫ s in 0..L, u s^4
    3*(L*I₄/V^2)^2 + 4*Real.pi*(L*I₄/V^2) + 3 ≤ L^2*Q/V := by
  let V := ∫ s in 0..L, u s^2
  let Q := ∫ s in 0..L, v s^2
  let I₄ := ∫ s in 0..L, u s^4
  change 0<V at vp
  have qpos : 0≤Q := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>sq_nonneg (v s))
  let A := ∫s in 0..L,(max (u s) 0)^2
  let N := ∫s in 0..L,(max (-u s) 0)^2
  let M := ∫s in 0..L,max (u s) 0
  have gn:=periodic_split_fourth lp du cv pu pv avg
  change 3*I₄^2≤(A^3+N^3)*Q at gn
  obtain ⟨total,mass,nh⟩:=periodic_nash_pair lp du cv pu pv avg vp
  change V=A+N at total
  change M^2*(A+N)≤L*(A*N) at mass
  rw [←total] at mass
  change (16*Real.pi^2/27)*(A^3+N^3)≤M^4*Q at nh
  obtain ⟨ap,np,mp',deficit⟩ := periodic_nash_deficit lp du
    cv pu pv avg vp
  change (A+N)^2/M^2 ≤ Q*(L-M^2*(1/A+1/N)) at deficit
  rw [←total] at deficit
  exact LengthGrowth.NashConstants.combine_sign_moments_deficit
    lp vp qpos ap np mp' total mass gn nh deficit

end LengthGrowth.BendingSublevel
end
#print axioms LengthGrowth.BendingSublevel.periodic_moment_deficit

section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve

/-- The joint test and the sharp fourth moment give a strict sign directly
at both positive and negative winding. -/
theorem deficit_bending_strict (c : ClosedFrenetCurve) {n : ℝ} (hn : 1 ≤ n^2)
    (turning : (∫s in 0..c.period,c.curvature s)=2*Real.pi*n)
    (above : (2*Real.pi*n)^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤(2*Real.pi*n)^2+allowance n) :
    c.energy*(∫s in 0..c.period,c.curvature s*c.force s)<c.period*c.dissipation := by
  by_contra! bad
  let L := c.period
  let B := 2*c.energy
  let μ := 2*Real.pi*n/L
  let u := fun s => c.curvature s-μ
  let V := ∫s in 0..L,u s^2
  let I₃ := ∫s in 0..L,u s^3
  let I₄ := ∫s in 0..L,u s^4
  let J := ∫s in 0..L,c.curvature s*c.force s
  let C := ∫s in 0..L,c.curvature s^3
  let Q := c.curvatureGradientSquare
  let P := L*μ^2
  have lp : 0<L := c.period_pos
  have pp : 0≤P := by dsimp [P];positivity
  have turn : L*μ=2*Real.pi*n := by dsimp [μ];field_simp
  have turn2 : (L*μ)^2=(2*Real.pi*n)^2 := by rw [turn]
  change (2*Real.pi*n)^2<B*L at above
  change B*L≤(2*Real.pi*n)^2+allowance n at below
  have mean := turning.trans turn.symm
  obtain ⟨avg,m2,m3,m4⟩ := BendingSublevel.centered_moments c.curvature_continuous mean
  change (∫s in 0..L,u s)=0 at avg
  change (∫s in 0..L,c.curvature s^2)=L*μ^2+V at m2
  change C=L*μ^3+3*μ*V+I₃ at m3
  change (∫s in 0..L,c.curvature s^4)=L*μ^4+6*μ^2*V+4*μ*I₃+I₄ at m4
  have bend : B=P+V := by
    change 2*((∫s in 0..L,c.curvature s^2)/2)=L*μ^2+V
    linarith only [m2]
  have piden : L*P=(2*Real.pi*n)^2 := by dsimp only [P];linarith only [turn2]
  rw [bend] at above below
  have vp : 0<V := pos_of_mul_pos_right (show 0<L*V by linarith only [above,piden]) lp.le
  have cap : V≤2*P := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [below,piden,allowance_upper hn]
  have joint:=c.physical_joint_force_test μ mean bad
  let X:=4*L*(2*μ*C-J)-B*(4*P-B)
  have fid : c.energy/(2*c.period)=B/(4*L) := by dsimp [B,L];ring
  dsimp only at joint
  rw [fid] at joint
  rw [mul_assoc 4 c.period (μ^2),mul_assoc 8 c.period (μ^2)] at joint
  change (2*μ*C-J-(B/(4*L))*(4*P-B))^2≤(8*P+B)*((B/(4*L))^2*B) at joint
  have xl : 4*L*(2*μ*C-J-(B/(4*L))*(4*P-B))=X := by dsimp [X];field_simp
  have sq : X^2≤(P+V)^3*(9*P+V) := by
    rw [←xl,mul_pow]
    calc
      _ ≤ (4*L)^2*((8*P+B)*((B/(4*L))^2*B)) := mul_le_mul_of_nonneg_left joint (sq_nonneg _)
      _ = _ := by rw [bend];field_simp;ring
  have xu := LengthGrowth.NashConstants.scaled_sixty_one pp vp.le cap sq
  have jid:=c.curvature_gradient_identity
  change Q=(∫s in 0..L,c.curvature s^4)/2-J at jid
  rw [m4] at jid
  have xeq : X=4*L*(Q-I₄/2+3*μ^2*V+(3/2)*L*μ^4)-(P+V)*(3*P-V) := by
    dsimp only [X]
    rw [bend,m3,jid]
    ring
  rw [xeq] at xu
  have quart : Q+61/50*μ^2*V≤I₄/2 := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    dsimp only [P] at xu
    linarith only [xu]
  have du (s : ℝ) : HasDerivAt u (c.curvature₁ s) s := (c.curvature_deriv s).sub_const μ
  have pu : Function.Periodic u L := fun s => congrArg (fun x=>x-μ) (c.curvature_periodic s)
  have gnash := BendingSublevel.periodic_moment_deficit lp du c.curvature₁_continuous
    pu c.curvature₁_periodic avg vp
  have i4 : 0≤I₄ := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>by positivity)
  have qband : 2*(L^2*Q/V+(61/50)*((2*Real.pi*n)^2))≤(L*V)*(L*I₄/V^2) := by
    apply le_of_mul_le_mul_right (a:=V) _ vp
    calc
      _ = 2*L^2*(Q+(61/50)*μ^2*V) := by rw [←turn2];field_simp
      _ ≤ L^2*I₄ := by linarith only [mul_le_mul_of_nonneg_left quart (sq_nonneg L)]
      _ = _ := by field_simp
  have dcap : L*V≤allowance n := by linarith only [piden,below]
  exact LengthGrowth.NashConstants.no_rate_deficit hn (by positivity) dcap qband gnash

end LengthGrowth.ClosedFrenetCurve
end

open MeasureTheory Set
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- The strictly inward arclength rate transfers to a derivative estimate
for the energy–length product of the parametrized flow. -/
theorem deficit_product_rate {n : ℝ} (hn : 1 ≤ n^2) {s : ℝ} (hs : 0 ≤ s)
    (turning : let p := (c.regularPositionAt hs).closedFrenetCurve
      (∫ x in 0..p.period, p.curvature x) = 2*Real.pi*n)
    (above : (2*Real.pi*n)^2 < 2*c.normalizedProduct s)
    (below : 2*c.normalizedProduct s ≤ (2*Real.pi*n)^2+allowance n) :
    c.energy s*c.lengthRate s < c.length s*c.dissipation s := by
  let g := c.regularPositionAt hs
  let p := g.closedFrenetCurve
  have e : p.energy=c.energy s := g.closedFrenetCurve_energy
  have d : p.dissipation=c.dissipation s := g.closedFrenetCurve_dissipation
  have l : p.period=c.length s := rfl
  have j : (∫ x in 0..p.period,p.curvature x*p.force x)=c.lengthRate s :=
    g.arclength_integral_curvature_force
  have u : 2*p.energy*p.period=2*c.normalizedProduct s := by
    rw [e,l,normalizedProduct]; ring
  have sign : p.energy*(∫ x in 0..p.period,p.curvature x*p.force x)<p.period*p.dissipation := by
    exact p.deficit_bending_strict hn turning (u ▸ above) (u ▸ below)
  rwa [e,j,l,d] at sign

/-- At a fixed level it suffices to identify the turning on boundary slices. -/
theorem deficit_product_barrier (hf : c.IsNormalFEF) {n : ℝ} (hn : 1 ≤ n^2) {C : ℝ}
    (above : (2*Real.pi*n)^2 < C) (below : C ≤ (2*Real.pi*n)^2+allowance n)
    (initial : 2*c.normalizedProduct 0 ≤ C)
    (turning : ∀ s (hs : 0 ≤ s), 2*c.normalizedProduct s = C →
      let p := (c.regularPositionAt hs).closedFrenetCurve
      (∫ x in 0..p.period,p.curvature x) = 2*Real.pi*n) :
    ∀ t, 0 ≤ t → 2*c.normalizedProduct t ≤ C := by
  intro t ht
  apply LengthGrowth.DefectFour.sublevel_forward ht
    (continuousOn_const.mul c.normalizedProduct_continuousOn) initial
  intro s hs eq
  change 2*c.normalizedProduct s = C at eq
  have sign := c.deficit_product_rate hn hs (turning s hs eq) (by rwa [eq]) (by rwa [eq])
  refine ⟨2*(c.energy s*c.lengthRate s-c.length s*c.dissipation s), by linarith, ?_⟩
  exact (c.normalizedProduct_right_derivative hf hs).const_mul 2

/-- Either sign of initial turning is allowed. Both the energy assumption
and the turning assumption refer to the given initial immersion. -/
theorem quarter_length_of_initial_deficit (hf : c.IsNormalFEF)
    {n : ℝ} (hn : 1 ≤ n^2)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi*n)
    (initial : 2*c.normalizedProduct 0 ≤ (2*Real.pi*n)^2+allowance n) :
    (∀ t, 0 ≤ t → 2*c.normalizedProduct t ≤ (2*Real.pi*n)^2+allowance n) ∧
      c.HasQuarterLengthBound := by
  have gap : (2*Real.pi*n)^2 < (2*Real.pi*n)^2+allowance n :=
    lt_add_of_pos_right _ (allowance_pos n)
  have bound := c.deficit_product_barrier hf hn gap le_rfl initial (by
    intro s hs _
    dsimp only
    rw [c.nash_closed_turn_at hf hs]
    exact turn)
  refine ⟨bound,?_⟩
  apply c.quarter_length_of_bounded_absoluteCurvature hf
  apply c.bounded_absoluteCurvature_of_bounded_energyLength
  refine ⟨((2*Real.pi*n)^2+allowance n)/2, fun t ht => ?_⟩
  change c.normalizedProduct t ≤ _
  linarith only [bound t ht]

theorem quarter_length_of_initial_deficit_one_turn (hf : c.IsNormalFEF)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi ∨
      arcTurn (c.position 0) 0 c.period = -(2*Real.pi))
    (initial : 2*c.normalizedProduct 0 ≤ 4*Real.pi^2+74) : c.HasQuarterLengthBound := by
  rcases turn with pos | neg
  · exact (c.quarter_length_of_initial_deficit hf (n := 1) (by norm_num)
      (by rw [pos,mul_one]) (by linarith only [initial, allowance_one])).2
  · exact (c.quarter_length_of_initial_deficit hf (n := -1) (by norm_num)
      (by rw [neg,mul_neg_one]) (by rw [allowance_neg]; linarith only [initial, allowance_one])).2

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ClosedFrenetCurve.deficit_bending_strict
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_deficit
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_deficit_one_turn
