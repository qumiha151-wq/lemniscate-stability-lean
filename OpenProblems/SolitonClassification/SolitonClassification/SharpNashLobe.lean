import SolitonClassification.SplitFourthMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.BendingSublevel

private def nashWeight (H x : ℝ) := Real.sqrt (max x 0*(H-max x 0))

private theorem weight_cont (H : ℝ) : Continuous (nashWeight H) := by unfold nashWeight;fun_prop

private theorem semicircle_area {H : ℝ} (hp : 0<H) :
    (∫x in 0..H,nashWeight H x)=Real.pi*H^2/8 := by
  let c := 2/H
  have cp : 0<c := by dsimp [c];positivity
  have endpt : c*H+(-1)=1 := by dsimp [c];field_simp;ring
  have point (x : ℝ) (hx : x∈uIcc (0:ℝ) H) :
      nashWeight H x=(H/2)*Real.sqrt (1-(c*x+(-1))^2) := by
    rw [uIcc_of_le hp.le] at hx
    have rad : x*(H-x)=(H/2)^2*(1-(c*x+(-1))^2) := by dsimp [c];field_simp;ring
    rw [nashWeight,max_eq_left hx.1,rad,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0≤H/2)]
  calc
    _ = ∫x in 0..H,(H/2)*Real.sqrt (1-(c*x+(-1))^2) := intervalIntegral.integral_congr point
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add (f:=fun x=>Real.sqrt (1-x^2)) cp.ne' (-1),
        endpt,mul_zero,zero_add,integral_sqrt_one_sub_sq,smul_eq_mul]
      dsimp [c]
      field_simp
      ring

/-- A continuous Cauchy test for one sign lobe, with sharp semicircle
constant. Its support is disjoint from the corresponding opposite-sign test. -/
theorem positive_nash_direction {a b z H : ℝ} (hz : z∈Icc a b) (hp : 0<H)
    {u v : ℝ → ℝ} (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (ua : u a=0) (ub : u b=0) (peak : u z=H) (cap : ∀s∈Icc a b,u s≤H) :
    ∃w : ℝ → ℝ, Continuous w ∧ (∀s,u s≤0 → w s=0) ∧
    (∫s in a..b,w s*v s)=Real.pi*H^2/4 ∧
    (∫s in a..b,w s^2)=H*(∫s in a..b,max (u s) 0)-(∫s in a..b,(max (u s) 0)^2) := by
  let h := nashWeight H
  let p := fun s=>max (u s) 0
  let w := fun s=>if s≤z then h (u s) else -(h (u s))
  let G := fun x=>∫y in 0..x,h y
  have cu := continuous_iff_continuousAt.mpr (fun s=>(du s).continuousAt)
  have ch : Continuous h := weight_cont H
  have cp : Continuous p := cu.max continuous_const
  have hmax : h (u z)=0 := by simp [peak,h,nashWeight,max_eq_left hp.le]
  have cw : Continuous w := by
    apply Continuous.if_le (ch.comp cu) (ch.comp cu).neg continuous_id continuous_const
    intro s hs
    change s=z at hs
    rw [hs];simp [hmax]
  refine ⟨w,cw,?_,?_,?_⟩
  · intro s hs
    have h0 : h (u s)=0 := by simp [h,nashWeight,max_eq_right hs]
    simp [w,h0]
  · have dG (x : ℝ) : HasDerivAt G (h x) x := intervalIntegral.integral_hasDerivAt_right
      (ch.intervalIntegrable 0 x) ch.stronglyMeasurable.stronglyMeasurableAtFilter ch.continuousAt
    have dc (s : ℝ) : HasDerivAt (fun x=>G (u x)) (h (u s)*v s) s := (dG (u s)).comp s (du s)
    have ci := (ch.comp cu).mul cv
    have int (x y : ℝ) : (∫s in x..y,h (u s)*v s)=G (u y)-G (u x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dc s) (ci.intervalIntegrable ..)
    have first : (∫s in a..z,w s*v s)=(∫s in a..z,h (u s)*v s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz.1] at hs
      simp [w,hs.2]
    have second : (∫s in z..b,w s*v s)= -(∫s in z..b,h (u s)*v s) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz.2] at hs
      rcases eq_or_lt_of_le hs.1 with he|hl
      · subst s;simp [w,hmax]
      · simp [w,not_le.mpr hl]
    rw [←intervalIntegral.integral_add_adjacent_intervals (f:=fun s=>w s*v s) ((cw.mul cv).intervalIntegrable a z)
      ((cw.mul cv).intervalIntegrable z b),first,second,int,int,ua,ub,peak]
    have area : G H=Real.pi*H^2/8 := semicircle_area hp
    have gz : G 0=0 := by simp [G]
    rw [area,gz]
    ring
  · have point (s : ℝ) (hs : s∈uIcc a b) : w s^2=H*p s-p s^2 := by
      rw [uIcc_of_le (le_trans hz.1 hz.2)] at hs
      have lo : 0≤p s := le_max_right _ _
      have hi : p s≤H := max_le (cap s hs) hp.le
      have square : h (u s)^2=p s*(H-p s) :=
        Real.sq_sqrt (mul_nonneg lo (sub_nonneg.mpr hi))
      by_cases le : s≤z <;> simp [w,le,square] <;> ring
    calc
      _ = ∫s in a..b,H*p s-p s^2 := intervalIntegral.integral_congr point
      _ = _ := by
        rw [intervalIntegral.integral_sub (f:=fun s=>H*p s) (g:=fun s=>p s^2)
          ((cp.const_mul H).intervalIntegrable ..) ((cp.pow 2).intervalIntegrable ..),
          intervalIntegral.integral_const_mul]

end ClosedSimilarity.LowBending.BendingSublevel
#print axioms ClosedSimilarity.LowBending.BendingSublevel.positive_nash_direction
