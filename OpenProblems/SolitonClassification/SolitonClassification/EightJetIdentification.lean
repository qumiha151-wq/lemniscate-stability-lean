import SolitonClassification.JetRateObstructions

noncomputable section
namespace ClosedSimilarity.JetSampling
set_option backward.isDefEq.respectTransparency false
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

def compatible (z : ℕ→ℝ) (a b : ℝ) : Prop :=
  (∀i≤4,loadRow z i=a*squareRow z i+b*z (i+1)) ∧
  (z 0=0 → z 1=0 → loadRow z 6=a*squareRow z 6+b*z 7)

theorem actual_compatible (s : ℝ) : compatible (sample u s) a b := by
  refine ⟨fun _ hi=>physical_row u s hi,?_⟩
  intro k0 k1
  exact measurement6 u s k0 (by simpa only [sample,eval1,coordinate1] using k1)

private theorem compatible_congr {z w : ℕ→ℝ} {A B : ℝ}
    (eq : ∀i≤8,z i=w i) (h : compatible w A B) : compatible z A B := by
  have e0:=eq 0 (by decide)
  have e1:=eq 1 (by decide)
  have e2:=eq 2 (by decide)
  have e3:=eq 3 (by decide)
  have e4:=eq 4 (by decide)
  have e5:=eq 5 (by decide)
  have e6:=eq 6 (by decide)
  have e7:=eq 7 (by decide)
  have e8:=eq 8 (by decide)
  constructor
  · intro i hi
    have obs:=h.1 i hi
    interval_cases i <;> simpa [loadRow,squareRow,e0,e1,e2,e3,e4,e5,e6,e7,e8] using obs
  · intro k0 k1
    have obs:=h.2 (e0 ▸ k0) (e1 ▸ k1)
    simpa [loadRow,squareRow,e0,e1,e2,e3,e4,e5,e6,e7,e8] using obs

theorem unique_compatible (pos : 0<a) (non : ∃s t,u.k s≠u.k t) (s : ℝ)
    {A B : ℝ} (candidate : compatible (sample u s) A B) : a=A ∧ b=B := by
  let z:=sample u s
  have actual:=actual_compatible u s
  have diff (i : ℕ) (hi : i≤4) :
      (a-A)*squareRow z i+(b-B)*z (i+1)=0 := by
    have one:=actual.1 i hi
    have two:=candidate.1 i hi
    change _*squareRow (sample u s) i+_*sample u s (i+1)=0
    linear_combination two-one
  obtain ⟨x,y,notEq⟩:=non
  by_cases zero : z 0=0
  · by_cases oz : z 1=0
    · by_cases tz : z 2=0
      · have th : z 3≠0 := by
          intro ez
          have line:=constant_of_four_zero_jets u pos s zero oz tz ez
          exact notEq ((line x).trans (line y).symm)
        have e2:=diff 2 (by decide)
        simp only [squareRow,zero,oz,tz] at e2
        have bp : (b-B)*z 3=0 := by linear_combination e2
        have br:=sub_eq_zero.mp ((mul_eq_zero.mp bp).resolve_right th)
        have e6:=actual.2 zero oz
        have g6:=candidate.2 zero oz
        change loadRow z 6=a*squareRow z 6+b*z 7 at e6
        change loadRow z 6=A*squareRow z 6+B*z 7 at g6
        have h6 : (a-A)*(20*z 3^2)=0 := by
          rw [br] at e6
          simp only [squareRow,zero,oz,tz] at e6 g6
          linear_combination g6-e6
        exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right (by positivity)),br⟩
      · have e1:=diff 1 (by decide)
        simp only [squareRow,zero,oz] at e1
        have bp : (b-B)*z 2=0 := by linear_combination e1
        have br:=sub_eq_zero.mp ((mul_eq_zero.mp bp).resolve_right tz)
        have e4:=diff 4 (by decide)
        simp only [squareRow,zero,oz,br] at e4
        have h4 : (a-A)*(6*z 2^2)=0 := by linear_combination e4
        exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (by positivity)),br⟩
    · have e0:=diff 0 (by decide)
      simp only [squareRow,zero] at e0
      have bp : (b-B)*z 1=0 := by linear_combination e0
      have br:=sub_eq_zero.mp ((mul_eq_zero.mp bp).resolve_right oz)
      have e2:=diff 2 (by decide)
      simp only [squareRow,zero,br] at e2
      have h2 : (a-A)*(2*z 1^2)=0 := by linear_combination e2
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (by positivity)),br⟩
  · have br : b=B := by
      by_contra neq
      let c:= -(a-A)/(b-B)
      have rows (i : ℕ) (hi : i≤4) : z (i+1)=c*squareRow z i := by
        dsimp only [c]
        field_simp [sub_ne_zero.mpr neq]
        linear_combination diff i hi
      have circle:=riccati_rows_force_circle u pos s c zero rows
      exact notEq ((circle x).trans (circle y).symm)
    have e0:=diff 0 (by decide)
    simp only [squareRow,br,sub_self,zero_mul,add_zero] at e0
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (pow_ne_zero 2 zero)),br⟩

/-- At every material point, agreement of signed curvature derivatives
through order eight identifies the full rate pair. The period may be zero. -/
theorem rates_identified_by_eight_jet (pos : 0<a) (non : ∃s t,u.k s≠u.k t)
    {A B M : ℝ} (v : PeriodicSupportProfile A B M) (s t : ℝ)
    (same : ∀j≤8,iteratedDeriv j u.k s=iteratedDeriv j v.k t) : a=A ∧ b=B :=
  unique_compatible u pos non s (compatible_congr same (actual_compatible v t))

#print axioms unique_compatible
#print axioms rates_identified_by_eight_jet
end ClosedSimilarity.JetSampling
