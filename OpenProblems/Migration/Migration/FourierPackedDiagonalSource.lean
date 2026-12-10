import Migration.FourierPackedCrossSource

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
open FourierWitness FourierWitness.Radix Source226 CrossRaw

def fieldBox (s : CertifiedSource) (T K : ℕ) (k : FieldIndex) : Prop :=
  (s.arrays.raw k).all (fun a=>decide (a.time≤T ∧ a.space≤K))=true

def lowInput (s : CertifiedSource) (b S T K : ℕ) :=
  let p:=s.encodedField b S T K
  lowValue F (place b (T*S+K)) (p .v) (p .da) (p .b) (p .a)

def topInput (s : CertifiedSource) (b S T K : ℕ) :=
  let p:=s.encodedField b S T K
  topValue F (place b (T*S+K)) (p .v) (p .w) (p .j) (p .dc) (p .b)

abbrev lowPoly (s : CertifiedSource) := lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a)

abbrev topPoly (s : CertifiedSource) := topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b)

private theorem encoded_eval (s : CertifiedSource) (b S T K : ℕ) (k : FieldIndex) (box : s.fieldBox T K k) :
    toComplex (s.encodedField b S T K k)=(place b (T*S+K):ℂ)*
      radixEval (radix b) (by dsimp [radix]; positivity) S (s.poly k) :=
  pack_eval_nat _ _ _ _ _ _ (raw_bound box le_rfl le_rfl)

theorem low_eval_raw (s : CertifiedSource) (b S T K : ℕ) (box : ∀k, s.fieldBox T K k) :
    toComplex (s.lowInput b S T K)=((radix b:ℤ):ℂ)^((2*(T*S+K):ℕ):ℤ)*
      radixEval (radix b) (by dsimp [radix]; positivity) S s.lowPoly := by
  rw [lowInput,lowValue,shift_power]
  simp only [toComplex_pair_add,toComplex_const,toComplex_gscale,toComplex_gprod,
    s.encoded_eval b S T K _ (box _),lowPoly,lowPolynomial,realScale,
    map_sub,map_mul,map_add,radixEval_C,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,Int.cast_natCast,
    Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  ring

theorem top_eval_raw (s : CertifiedSource) (b S T K : ℕ) (box : ∀k, s.fieldBox T K k) :
    toComplex (s.topInput b S T K)=((radix b:ℤ):ℂ)^((4*(T*S+K):ℕ):ℤ)*
      radixEval (radix b) (by dsimp [radix]; positivity) S s.topPoly := by
  rw [topInput,topValue,shift_power]
  simp only [toComplex_pair_add,toComplex_const,toComplex_gscale,toComplex_gprod,
    s.encoded_eval b S T K _ (box _),topPoly,topPolynomial,realScale,
    map_sub,map_mul,map_add,radixEval_C,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,Int.cast_natCast,
    Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  ring

private theorem poly_grid (s : CertifiedSource) (T K : ℕ) (k : FieldIndex) (h : s.fieldBox T K k) :
    FrequencyGrid (s.poly k) T K := center_grid _ _ _ _ h

theorem low_grid_raw (s : CertifiedSource) (T K : ℕ) (box : ∀k,s.fieldBox T K k) :
    FrequencyGrid s.lowPoly (2*(T:ℤ)) (2*(K:ℤ)) := by
  have g:=fun k=>s.poly_grid T K k (box k)
  have z:=FrequencyGrid.constant (r:= -(F:ℝ)^2) ⟨-(F:ℤ)^2,by push_cast;rfl⟩
  have v:=((g .v).mul (g .v)).scale (r:=100) ⟨100,by norm_num⟩
  have d:=(g .da).scale (r:=40*(F:ℝ)) ⟨40*(F:ℤ),by push_cast;rfl⟩
  have b:=(g .b).scale (r:=80*(F:ℝ)) ⟨80*(F:ℤ),by push_cast;rfl⟩
  have a:=((g .a).mul (g .a)).scale (r:=40) ⟨40,by norm_num⟩
  exact (((((z.sub v).add d).add b).sub a).enlarge (by omega) (by omega))

theorem top_grid_raw (s : CertifiedSource) (T K : ℕ) (box : ∀k,s.fieldBox T K k) :
    FrequencyGrid s.topPoly (4*(T:ℤ)) (4*(K:ℤ)) := by
  have g:=fun k=>s.poly_grid T K k (box k)
  have z:=FrequencyGrid.constant (r:=39*(F:ℝ)^4) ⟨39*(F:ℤ)^4,by push_cast;rfl⟩
  have w:=((g .w).mul (g .w)).scale (r:=120*(F:ℝ)^2) ⟨120*(F:ℤ)^2,by push_cast;rfl⟩
  have j:=((g .v).mul (g .j)).scale (r:=140*(F:ℝ)^2) ⟨140*(F:ℤ)^2,by push_cast;rfl⟩
  have v:=(((g .v).mul (g .v)).mul ((g .v).mul (g .v))).scale (r:=50) ⟨50,by norm_num⟩
  have d:=(g .dc).scale (r:=40*(F:ℝ)^3) ⟨40*(F:ℤ)^3,by push_cast;rfl⟩
  have b:=((g .b).mul (g .b)).scale (r:=40*(F:ℝ)^2) ⟨40*(F:ℤ)^2,by push_cast;rfl⟩
  exact ((((((z.add w).add j).add v).add d).sub b).enlarge (by omega) (by omega))

theorem low_size (s : CertifiedSource) (b : ℕ)
    (h : lowCap s.row*F^4 < offset b*F^2*s.row.denominator^4) :
    weight s.lowPoly<(offset b:ℝ) := by
  have ⟨_,_,hd,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  have hd' : (0:ℝ)<s.row.denominator := by exact_mod_cast hd
  have hf : (0:ℝ)<F := by norm_num [F]
  have lim : (lowCap s.row:ℝ)*F^4 < (offset b:ℝ)*(F:ℝ)^2*(s.row.denominator:ℝ)^4 :=
    by exact_mod_cast h
  exact (mul_lt_mul_iff_left₀ (pow_pos hf 2)).1
    ((mul_lt_mul_iff_left₀ (pow_pos hd' 4)).1 (s.low_mass.trans_lt lim))

theorem top_size (s : CertifiedSource) (b : ℕ)
    (h : topCap s.row*F^4 < offset b*s.row.denominator^4) :
    weight s.topPoly<(offset b:ℝ) := by
  have ⟨_,_,hd,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  have hd' : (0:ℝ)<s.row.denominator := by exact_mod_cast hd
  have lim : (topCap s.row:ℝ)*F^4 < (offset b:ℝ)*(s.row.denominator:ℝ)^4 := by exact_mod_cast h
  exact (mul_lt_mul_iff_left₀ (pow_pos hd' 4)).1 (s.top_mass.trans_lt lim)

theorem low_digits (s : CertifiedSource) (b S T K d : ℕ) (hb : 0<b) (box : ∀k,s.fieldBox T K k)
    (hS : 0<(S:ℤ)) (hw : 4*(K:ℤ)<S)
    (hi : ((4*(T*S+K):ℕ):ℤ)<(2^d:ℕ)) (size : weight s.lowPoly<(offset b:ℝ)) :
    let z:=s.lowInput b S T K
    weight s.lowPoly=((norm b d z.1+norm b d z.2:ℕ):ℝ) := by
  have grid:=s.low_grid_raw T K box
  refine weight_from_packed (kLo:= -(2*(K:ℤ))) hb grid.1 ?_ size _ (s.low_eval_raw b S T K box)
  apply fits_of_box grid.2 hS (by omega)
  · push_cast;nlinarith only
  · push_cast at *;nlinarith only [hi]

theorem top_digits (s : CertifiedSource) (b S T K d : ℕ) (hb : 0<b) (box : ∀k,s.fieldBox T K k)
    (hS : 0<(S:ℤ)) (hw : 8*(K:ℤ)<S)
    (hi : ((8*(T*S+K):ℕ):ℤ)<(2^d:ℕ)) (size : weight s.topPoly<(offset b:ℝ)) :
    let z:=s.topInput b S T K
    weight s.topPoly=((norm b d z.1+norm b d z.2:ℕ):ℝ) := by
  have grid:=s.top_grid_raw T K box
  refine weight_from_packed (kLo:= -(4*(K:ℤ))) hb grid.1 ?_ size _ (s.top_eval_raw b S T K box)
  apply fits_of_box grid.2 hS (by omega)
  · push_cast;nlinarith only
  · push_cast at *;nlinarith only [hi]

end MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.low_digits
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.top_digits
