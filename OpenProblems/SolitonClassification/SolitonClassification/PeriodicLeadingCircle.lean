import SolitonClassification.ComplexStressLeadingCharts

noncomputable section
open Complex Filter Set Function
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

def PolynomialRelation.shift {k : ℝ→ℝ} (P : PolynomialRelation k) {s : ℝ} (period : Periodic k s) :
    PolynomialRelation k where
  degree := P.degree
  positive := P.positive
  leading := fun z=>P.leading (z+s)
  lower := fun i z=>P.lower i (z+s)
  leading_analytic z := (P.leading_analytic _).comp (analyticAt_id.add analyticAt_const)
  lower_analytic i z := (P.lower_analytic i _).comp (analyticAt_id.add analyticAt_const)
  trace t := by simpa only [Complex.ofReal_add,period t] using P.trace (t+s)

theorem covered_of_horizontal_shifts {k : ℝ→ℝ} (P : PolynomialRelation k) {L : ℝ}
    (per : Periodic k L)
    (move : ∀z : ℂ,∃n : ℤ,P.leading (z+((n • L : ℝ):ℂ))≠0) : PolynomialRelationsCover k :=
  fun z=>by
    obtain ⟨n,nz⟩:=move z
    exact ⟨P.shift (per.zsmul n),nz⟩

theorem shifts_of_finite_leading_zeros (C : ℂ→ℂ) {L : ℝ} (pn : L≠0)
    (finite : {z | C z=0}.Finite) : ∀z : ℂ,∃n : ℤ,C (z+((n • L : ℝ):ℂ))≠0 := by
  intro z
  by_contra! no
  let shift:=fun n:ℤ=>z+((n • L : ℝ):ℂ)
  have inj : Injective shift := by
    intro n m nm
    have e : z+((n • L : ℝ):ℂ)=z+((m • L : ℝ):ℂ) := nm
    have eq : (n:ℝ)*L=(m:ℝ)*L := by
      simpa only [zsmul_eq_mul] using Complex.ofReal_injective (add_left_cancel e)
    exact_mod_cast mul_right_cancel₀ pn eq
  exact (Set.infinite_range_of_injective inj) (Set.Finite.subset finite (by
    rintro _ ⟨n,rfl⟩
    exact no n))

def PolynomialRelation.of_accumulation {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    {n : ℕ} (pn : 0<n) (A : Fin n→ℂ→ℂ) (C : ℂ→ℂ)
    (ac : ∀z,AnalyticAt ℂ C z) (an : ∀i z,AnalyticAt ℂ (A i) z)
    (law : ∃r : ℝ,∃ᶠ (t:ℝ) in 𝓝[≠] r,C (t:ℂ)*(p.k t:ℂ)^n+∑i,A i (t:ℂ)*(p.k t:ℂ)^(i:ℕ)=0) :
    PolynomialRelation p.k where
  degree := n
  positive := pn
  leading := C
  lower := A
  leading_analytic := ac
  lower_analytic := an
  trace := by
    let H:=fun t:ℝ=>C (t:ℂ)*(p.k t:ℂ)^n+∑i,A i (t:ℂ)*(p.k t:ℂ)^(i:ℕ)
    have analytic : AnalyticOnNhd ℝ H univ := by
      intro t _
      have kreg:=physical_real_analytic p (stress_uniform_existence a b) t
      have lc : AnalyticAt ℝ (fun s:ℝ=>C (s:ℂ)) t := (ac (t:ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
      have cc (i) : AnalyticAt ℝ (fun s:ℝ=>A i (s:ℂ)) t := (an i (t:ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
      have each (i : Fin n) : AnalyticAt ℝ (fun s:ℝ=>A i (s:ℂ)*(p.k s:ℂ)^(i:ℕ)) t := (cc i).mul (kreg.pow _)
      exact (lc.mul (kreg.pow n)).add (Finset.analyticAt_fun_sum Finset.univ (fun i _=>each i))
    obtain ⟨t,ht⟩:=law
    exact fun s=>congrFun (analytic.eq_of_frequently_eq (fun _ _=>analyticAt_const) ht) s

end ClosedSimilarity.ComplexStress
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open ComplexStress

/-- Zeros of the leading coefficient are allowed if they do not contain a
complete integer translate orbit of the real arclength period. -/
theorem algebraic_circle_of_leading_shifts (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    {n : ℕ} (pn : 0<n) (A : Fin n→ℂ→ℂ) (C : ℂ→ℂ)
    (ac : ∀z,AnalyticAt ℂ C z) (an : ∀i z,AnalyticAt ℂ (A i) z)
    (eq : ∃r : ℝ,∃ᶠ (t:ℝ) in 𝓝[≠] r,C (t:ℂ)*(c.k t:ℂ)^n+∑i,A i (t:ℂ)*(c.k t:ℂ)^(i:ℕ)=0)
    (move : ∀z : ℂ,∃j : ℤ,C (z+((j • c.period : ℝ):ℂ))≠0) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  let P:=PolynomialRelation.of_accumulation p pn A C ac an (by rw [hk];exact eq)
  obtain ⟨K,kn,flat⟩:=covered_coefficient_circle p c.period_pos
    (covered_of_horizontal_shifts P p.periodic_k move)
  rw [hk] at flat
  obtain ⟨O,Z,zn,pos⟩:=c.low_bending_circle_parametrization K kn flat
  exact ⟨K,O,Z,kn,zn,flat,pos⟩

theorem algebraic_circle_of_finite_leading_zeros (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    {n : ℕ} (pn : 0<n) (A : Fin n→ℂ→ℂ) (C : ℂ→ℂ)
    (ac : ∀z,AnalyticAt ℂ C z) (an : ∀i z,AnalyticAt ℂ (A i) z)
    (eq : ∃r : ℝ,∃ᶠ (t:ℝ) in 𝓝[≠] r,C (t:ℂ)*(c.k t:ℂ)^n+∑i,A i (t:ℂ)*(c.k t:ℂ)^(i:ℕ)=0)
    (finite : {z | C z=0}.Finite) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) :=
  c.algebraic_circle_of_leading_shifts a b vx vy law pn A C ac an eq
    (shifts_of_finite_leading_zeros C c.period_pos.ne' finite)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.algebraic_circle_of_leading_shifts

