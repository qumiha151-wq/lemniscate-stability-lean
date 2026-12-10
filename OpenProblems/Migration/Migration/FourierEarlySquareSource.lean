import Migration.FourierEarlySquareWord
import Migration.FourierArithmeticTransfer

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open FourierWitness FourierWitness.Radix CrossRaw

theorem exact_center (s : Spec) (l : List Raw) (N : ℕ) (data : pureCounts s l=(N,0))
    (zero : zeroSpaceCheck l=true) (hd : 0<s.divisor) (hg : 0<s.grid) (t x : ℝ) :
    eval t x (centerPoly s l)=(((s.grid:ℝ)*(rawField s l t x).actual:ℝ):ℂ) := by
  have fits' : fits s l s.grid ⟨N,0⟩=true := by
    rw [←pureFits_eq,pureFits,data]
    exact decide_eq_true ⟨hd,hg,hg,rfl,by simp⟩
  have rad:= (agrees_of_fits s l s.grid ⟨N,0⟩ fits' t x).2
  have z : (rawField s l t x).radius=0 := by simpa using rad
  have close:=(rawField s l t x).error_bound
  rw [z,abs_nonpos_iff] at close
  rw [sub_eq_zero.mp close]
  exact centerPoly_eval_of_check s l t x hd hg zero

theorem center_cap (s : Spec) (l : List Raw) (N : ℕ) (data : pureCounts s l=(N,0)) :
    weight (centerPoly s l)≤N := by
  have h:=weight_centerPoly_signed s l
  rw [signedSize_sum,show counts s l=(N,0) from data] at h
  exact h

theorem Coeff.potential (m : Coeff) {v w h : Poly} (k g H t x : ℝ)
    (D V W : ℕ) (quartic : 16*m.quartic*V^4=29*D) (gradient : 2*m.gradient*W^2=D)
    (ev : eval t x v=(((V:ℝ)*k:ℝ):ℂ)) (ew : eval t x w=(((W:ℝ)*g:ℝ):ℂ))
    (eh : eval t x h=(H:ℂ)) :
    (D:ℝ)*earlyPotential k g≤weight (m.polynomial v w h)+m.constant := by
  have k' : 16*(m.quartic:ℝ)*(V:ℝ)^4=29*D := by exact_mod_cast quartic
  have g' : 2*(m.gradient:ℝ)*(W:ℝ)^2=D := by exact_mod_cast gradient
  have eq : eval t x (m.polynomial v w h)=(((D:ℝ)*earlyPotential k g+
        (m.witness:ℝ)*H^2-m.constant:ℝ):ℂ) := by
    calc
      _ = (((m.quartic:ℝ)*(V*k)^4+m.gradient*(W*g)^2+m.witness*H^2-m.constant:ℝ):ℂ) := by
        simp [Coeff.polynomial,realScale,ev,ew,eh]
        ring
      _ = _ := by
        apply congrArg Complex.ofReal
        unfold earlyPotential
        linear_combination (k^4/16)*k'+(g^2/2)*g'
  have val:=eval_bound (m.polynomial v w h) t x
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at val
  have pos : 0≤(m.witness:ℝ)*H^2 := by positivity
  linarith only [val,le_abs_self ((D:ℝ)*earlyPotential k g+m.witness*H^2-m.constant),pos]

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Coeff.potential
