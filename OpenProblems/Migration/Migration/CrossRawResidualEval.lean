import Migration.CrossRawEvaluation
import Migration.CrossRawQuartic226
import Migration.FourierSource226Margin

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open FourierWitness FourierWitness.Radix

theorem pack_eval_nat (bits S T K : ℕ) (s : Spec) (l : List Raw)
    (bound : ∀a∈l,a.time≤T ∧ a.space≤K) :
    toComplex (fieldPack bits S T K s l)=(place bits (T*S+K):ℂ)*
        radixEval (radix bits) (by dsimp [radix]; positivity) S (centerPoly s l) := by
  rw [fieldPack_eval bits S T K s l bound,place_complex]
  have e : (T:ℤ)*S+K=((T*S+K:ℕ):ℤ) := by push_cast; rfl
  rw [e,zpow_natCast]

theorem shift_power (bits h n : ℕ) :
    ((radix bits:ℤ):ℂ)^((n*h:ℕ):ℤ)=(place bits h:ℂ)^n := by
  rw [zpow_natCast,place_complex,Nat.mul_comm,pow_mul]

theorem crossValue_eval (f h : ℤ) (db c b a : ℤ×ℤ) :
    toComplex (crossValue f h db c b a)=(f:ℂ)*h*(toComplex db+toComplex c)-toComplex b*toComplex a := by
  apply Complex.ext <;> simp [crossValue,Complex.mul_re,Complex.mul_im]

@[simp] theorem toComplex_gscale (f : ℤ) (z : ℤ×ℤ) :
    toComplex (gaussianScale f z)=(f:ℂ)*toComplex z := by
  apply Complex.ext <;> simp [gaussianScale,Complex.mul_re,Complex.mul_im] 

@[simp] theorem toComplex_gprod (z w : ℤ×ℤ) :
    toComplex (gaussianProduct z w)=toComplex z*toComplex w := by
  apply Complex.ext <;> simp [gaussianProduct,Complex.mul_re,Complex.mul_im]

@[simp] theorem toComplex_pair_add (z w : ℤ×ℤ) :
    toComplex (add z w)=toComplex z+toComplex w := toComplex_add z w

@[simp] theorem toComplex_const (v : ℤ) : toComplex (v,0)=(v:ℂ) := by simp [toComplex]

theorem raw_bound {l : List Raw} {T K U V : ℕ}
    (check : l.all (fun a=>decide (a.time≤U ∧ a.space≤V))=true) (hu : U≤T) (hv : V≤K) :
    ∀a∈l,a.time≤T ∧ a.space≤K := by
  intro a ha
  obtain ⟨t,k⟩:=of_decide_eq_true (List.all_eq_true.mp check a ha)
  exact ⟨t.trans hu,k.trans hv⟩

namespace Concrete
open Source226
local notation "Eₓ" => radixEval (radix 128) (by decide) 433
local notation "E₀" => radixEval (radix 192) (by decide) 777

theorem cross_eval : toComplex concrete=((radix 128:ℤ):ℂ)^(3680:ℤ)*
    Eₓ (crossPolynomial F dbPoly cPoly bPoly aPoly) := by
  let h : ℂ:=place 128 1840
  have p (s : Spec) (l : List Raw) (ok : ∀a∈l,a.time≤4 ∧ a.space≤108) :
      toComplex (fieldPack 128 433 4 108 s l)=h*Eₓ (centerPoly s l) := pack_eval_nat _ _ _ _ _ _ ok
  have hr : ((radix 128:ℤ):ℂ)^(3680:ℤ)=h^2 := shift_power 128 1840 2
  rw [concrete,crossValue_eval,p _ _ (raw_bound raw_frequency_rectangles.2.2.1 le_rfl le_rfl),
      p _ _ (raw_bound raw_frequency_rectangles.2.2.2 le_rfl le_rfl),
      p _ _ (raw_bound raw_frequency_rectangles.2.2.1 le_rfl le_rfl),
      p _ _ (raw_bound raw_frequency_rectangles.2.1 le_rfl le_rfl),hr]
  simp only [crossPolynomial,realScale,map_sub,map_mul,map_add,radixEval_C,
      dbPoly,cPoly,bPoly,aPoly,Complex.ofReal_natCast,Int.cast_natCast]
  change (F:ℂ)*h*(h*Eₓ _+h*Eₓ _)-(h*Eₓ _)*(h*Eₓ _)=_
  ring

theorem actual_cross_weight : (40*(F:ℝ)^2)*weight (crossPolynomial F dbPoly cPoly bPoly aPoly)=certifiedRow.normX := by
  have w:=weight_from_packed (bits:=128) (d:=13) (by decide) cross_grid.1 cross_radix_fits
    (by rw [show (offset 128:ℝ)=(2:ℝ)^127 by norm_num [offset]]; exact cross_weight) concrete cross_eval
  rw [w]
  exact_mod_cast exact_cross_integer

theorem actual_cross_bound (t x : ℝ) :
    |riccati01 (dbField t x).center (cField t x).center (bField t x).center (aField t x).center| ≤
      (certifiedRow.normX:ℝ)/(40*(F:ℝ)^4) := by
  have hf : 0<(F:ℝ) := by norm_num [F]
  apply (le_div_iff₀ (by positivity)).mpr
  have h:=mul_le_mul_of_nonneg_left (cross_center_bound t x)
    (show 0≤40*(F:ℝ)^2 by positivity)
  rw [actual_cross_weight] at h
  convert h using 1; ring

end Concrete
end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete.actual_cross_bound
