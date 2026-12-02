import SolitonClassification.SixfoldInflectionCount
import Mathlib.Algebra.Ring.Periodic

noncomputable section
open Set
namespace ClosedSimilarity.CurvaturePeriod

theorem periodic_deriv {f : ℝ → ℝ} {p : ℝ} (h : Function.Periodic f p) :
    Function.Periodic (deriv f) p := by
  intro s
  rw [←deriv_comp_add_const,funext h]

/-- A downward simple crossing, together with reflection and the uniqueness of
the half-arc zero, determines the entire real period group. -/
theorem period_iff_integer_pair {k : ℝ → ℝ} {T t : ℝ} (ht : t∈Ioo 0 T)
    (even : ∀s,k (-s)=k s) (per : Function.Periodic k (2*T))
    (zt : k t=0) (dt : deriv k t<0) (unique : ∀s∈Icc 0 T,k s=0 → s=t)
    (H : ℝ) : Function.Periodic k H ↔ ∃n : ℤ,H=(n:ℝ)*(2*T) := by
  let P:=2*T
  have hp : 0<P := by dsimp [P];linarith [ht.1,ht.2]
  have mirror (s : ℝ) : k (P-s)=k s := by rw [show P-s=(-s)+P by ring,per,even]
  have dm (s : ℝ) : deriv k (P-s)= -deriv k s := by
    have a:=congrArg (fun f : ℝ → ℝ =>deriv f s) (funext mirror)
    change deriv (fun x=>k (P-x)) s=deriv k s at a
    rw [deriv_comp_const_sub] at a
    linarith
  constructor
  · intro period
    let x:=t+H
    let n:=⌊x/P⌋
    let v:=x-(n:ℝ)*P
    have nl : (n:ℝ)≤x/P := Int.floor_le _
    have nh : x/P<(n:ℝ)+1 := Int.lt_floor_add_one _
    have left:=(le_div_iff₀ hp).mp nl
    have right:=(div_lt_iff₀ hp).mp nh
    have vl : 0≤v := by dsimp only [v];linarith
    have vh : v<P := by dsimp only [v];nlinarith
    have e : v+(n:ℝ)*P=x := by dsimp [v];ring
    have kz : k v=0 := by rw [←(per.int_mul n) v,e,show x=t+H by rfl,period,zt]
    have kd : deriv k v<0 := by
      rw [←((periodic_deriv per).int_mul n) v,e,show x=t+H by rfl,periodic_deriv period]
      exact dt
    have vt : v=t := by
      by_cases low : v≤T
      · exact unique v ⟨vl,low⟩ kz
      · have hv : P-v∈Icc 0 T := ⟨(sub_pos.mpr vh).le,by dsimp [P];linarith⟩
        have flip:=unique (P-v) hv ((mirror v).trans kz)
        have r:=dm v
        rw [flip] at r
        linarith
    refine ⟨n,?_⟩
    change H=(n:ℝ)*P
    dsimp only [x] at e
    linarith
  · rintro ⟨n,rfl⟩
    exact per.int_mul n

end ClosedSimilarity.CurvaturePeriod
#print axioms ClosedSimilarity.CurvaturePeriod.period_iff_integer_pair
