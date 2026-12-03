import Migration.CrossRawResidualEval

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
open FourierWitness FourierWitness.Radix Source226

private theorem witness_bounds {l : List Raw}
    (h : l.all (fun a=>decide (a.time≤4 ∧ a.space≤108))=true) :
    ∀a∈l,a.time≤10 ∧ a.space≤108 := raw_bound h (by decide) le_rfl

private theorem angle_bounds : ∀a∈angle,a.time≤10 ∧ a.space≤108 :=
  raw_bound raw_frequency_rectangles.1 le_rfl (by decide)

theorem low_eval : toComplex lowConcrete=((radix 128:ℤ):ℂ)^(8876:ℤ)*
    radixEval (radix 128) (by decide) 433 (lowPolynomial F vPoly daPoly bPoly aPoly) := by
  let E:=radixEval (radix 128) (by decide) 433
  let h : ℂ:=place 128 4438
  have p (s : Spec) (l : List Raw) (ok : ∀a∈l,a.time≤10 ∧ a.space≤108) :
      toComplex (fieldPack 128 433 10 108 s l)=h*E (centerPoly s l) := pack_eval_nat _ _ _ _ _ _ ok
  have hr : ((radix 128:ℤ):ℂ)^(8876:ℤ)=h^2 := shift_power 128 4438 2
  rw [lowConcrete,lowValue,hr]
  simp only [toComplex_pair_add,toComplex_const,toComplex_gscale,toComplex_gprod,
    p vSpec angle angle_bounds,p daSpec witnessA (witness_bounds raw_frequency_rectangles.2.1),
    p aSpec witnessA (witness_bounds raw_frequency_rectangles.2.1),
    p bSpec witnessB (witness_bounds raw_frequency_rectangles.2.2.1)]
  simp only [lowPolynomial,realScale,map_sub,map_mul,map_add,radixEval_C,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Int.cast_natCast,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  change _=h^2*(-(F:ℂ)^2-100*(E vPoly*E vPoly)+40*F*E daPoly+80*F*E bPoly-40*(E aPoly*E aPoly))
  dsimp only [vPoly,daPoly,bPoly,aPoly,h]
  ring

theorem top_eval : toComplex topConcrete=((radix 192:ℤ):ℂ)^(31512:ℤ)*
    radixEval (radix 192) (by decide) 777 (topPolynomial F vPoly wPoly jPoly dcPoly bPoly) := by
  let E:=radixEval (radix 192) (by decide) 777
  let h : ℂ:=place 192 7878
  have p (s : Spec) (l : List Raw) (ok : ∀a∈l,a.time≤10 ∧ a.space≤108) :
      toComplex (fieldPack 192 777 10 108 s l)=h*E (centerPoly s l) := pack_eval_nat _ _ _ _ _ _ ok
  have hr : ((radix 192:ℤ):ℂ)^(31512:ℤ)=h^4 := shift_power 192 7878 4
  rw [topConcrete,topValue,hr]
  simp only [toComplex_pair_add,toComplex_const,toComplex_gscale,toComplex_gprod,
    p vSpec angle angle_bounds,p wSpec angle angle_bounds,p jSpec angle angle_bounds,
    p dcSpec witnessC (witness_bounds raw_frequency_rectangles.2.2.2),
    p bSpec witnessB (witness_bounds raw_frequency_rectangles.2.2.1)]
  simp only [topPolynomial,realScale,map_sub,map_mul,map_add,radixEval_C,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Int.cast_natCast,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  change _=h^4*(39*(F:ℂ)^4+120*(F:ℂ)^2*(E wPoly*E wPoly)+140*(F:ℂ)^2*(E vPoly*E jPoly)+
    50*((E vPoly*E vPoly)*(E vPoly*E vPoly))+40*(F:ℂ)^3*E dcPoly-40*(F:ℂ)^2*(E bPoly*E bPoly))
  dsimp only [vPoly,wPoly,jPoly,dcPoly,bPoly,h]
  ring

theorem low_digits_weight : weight (lowPolynomial F vPoly daPoly bPoly aPoly)=
    ((norm 128 15 lowConcrete.1+norm 128 15 lowConcrete.2:ℕ):ℝ) :=
  weight_from_packed (bits:=128) (d:=15) (by decide) low_grid.1 low_radix_fits
    (by rw [show (offset 128:ℝ)=(2:ℝ)^127 by norm_num [offset]]; exact low_weight) _ low_eval

theorem top_digits_weight : weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly)=
    ((norm 192 16 topConcrete.1+norm 192 16 topConcrete.2:ℕ):ℝ) :=
  weight_from_packed (bits:=192) (d:=16) (by decide) top_grid.1 top_radix_fits
    (by rw [show (offset 192:ℝ)=(2:ℝ)^191 by norm_num [offset]]; exact top_weight) _ top_eval

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete.top_digits_weight
