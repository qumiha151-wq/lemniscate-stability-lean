import Migration.CrossRawResidualEval
import Migration.RiccatiRawWidthTransfer

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
open FourierWitness FourierWitness.Radix Source226 CrossRaw

def encodedField (s : CertifiedSource) (b S T K : ℕ) (k : FieldIndex) :=
  fieldPack b S T K (s.arrays.spec k) (s.arrays.raw k)

def crossInput (s : CertifiedSource) (b S T K : ℕ) :=
  let f:=s.encodedField b S T K
  crossValue F (place b (T*S+K)) (f .db) (f .c) (f .b) (f .a)

abbrev crossPoly (s : CertifiedSource) := crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a)

def crossBox (s : CertifiedSource) (T K : ℕ) : Prop :=
  ∀ k∈([FieldIndex.db,.c,.b,.a] : List FieldIndex),
    (s.arrays.raw k).all (fun a=>decide (a.time≤T ∧ a.space≤K))=true

theorem cross_eval_raw (s : CertifiedSource) (b S T K : ℕ) (box : s.crossBox T K) :
    toComplex (s.crossInput b S T K) = ((radix b:ℤ):ℂ)^((2*(T*S+K):ℕ):ℤ)*
      radixEval (radix b) (by dsimp [radix]; positivity) S s.crossPoly := by
  let E:=radixEval (radix b) (by dsimp [radix]; positivity) S
  let h : ℂ:=place b (T*S+K)
  have p (k : FieldIndex) (hk : k∈([FieldIndex.db,.c,.b,.a] : List FieldIndex)) :
      toComplex (s.encodedField b S T K k)=h*E (s.poly k) :=
    pack_eval_nat _ _ _ _ _ _ (raw_bound (box k hk) le_rfl le_rfl)
  rw [crossInput,crossValue_eval,p .db (by decide),p .c (by decide),p .b (by decide),p .a (by decide),
      shift_power b (T*S+K) 2]
  simp only [crossPoly,crossPolynomial,realScale,map_sub,map_mul,map_add,radixEval_C,
    Complex.ofReal_natCast,Int.cast_natCast]
  change (F:ℂ)*h*(h*E _+h*E _)-(h*E _)*(h*E _)=h^2*((F:ℂ)*(E _+E _)-E _*E _)
  ring

theorem cross_grid_raw (s : CertifiedSource) (T K : ℕ) (box : s.crossBox T K) :
    FrequencyGrid s.crossPoly ((T:ℤ)+T) ((K:ℤ)+K) := by
  have g (k : FieldIndex) (hk : k∈([FieldIndex.db,.c,.b,.a] : List FieldIndex)) :
      FrequencyGrid (s.poly k) T K := center_grid _ _ T K (box k hk)
  have plus : FrequencyGrid (s.poly .db+s.poly .c) T K := by
    simpa only [max_self] using (g .db (by decide)).add (g .c (by decide))
  have scaled := (plus.scale (r:=(F:ℝ)) ⟨F,by norm_cast⟩).enlarge
    (show (T:ℤ)≤T+T by omega) (show (K:ℤ)≤K+K by omega)
  simpa only [crossPoly,crossPolynomial,max_self,Nat.cast_add] using
    scaled.sub ((g .b (by decide)).mul (g .a (by decide)))

theorem cross_digits (s : CertifiedSource) (b S T K d : ℕ) (hb : 0<b) (box : s.crossBox T K)
    (hS : 0<(S:ℤ)) (hw : (K:ℤ)+K-(-((K:ℤ)+K))<S)
    (hi : ((2*(T*S+K):ℕ):ℤ)+((T:ℤ)+T)*S+((K:ℤ)+K)<(2^d:ℕ))
    (size : weight s.crossPoly<(offset b:ℝ)) :
    let z:=s.crossInput b S T K
    weight s.crossPoly=((norm b d z.1+norm b d z.2:ℕ):ℝ) := by
  have grid:=s.cross_grid_raw T K box
  have lo : 0≤((2*(T*S+K):ℕ):ℤ)+(-((T:ℤ)+T))*S+(-((K:ℤ)+K)) := by push_cast; nlinarith only
  exact weight_from_packed hb grid.1 (fits_of_box grid.2 hS hw lo hi) size _ (s.cross_eval_raw b S T K box)

theorem cross_size (s : CertifiedSource) (b : ℕ)
    (h : crossCap s.row*F^4 < offset b*(40*F^2)*s.row.denominator^4) :
    weight s.crossPoly<(offset b:ℝ) := by
  have ⟨_,_,hd,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  have hd' : (0:ℝ)<s.row.denominator := by exact_mod_cast hd
  have hf : (0:ℝ)<F := by norm_num [F]
  have lim : (crossCap s.row:ℝ)*F^4 < (offset b:ℝ)*(40*(F:ℝ)^2)*(s.row.denominator:ℝ)^4 :=
    by exact_mod_cast h
  have a:=(mul_lt_mul_iff_left₀ (pow_pos hd' 4)).1 (s.cross_mass.trans_lt lim)
  exact (mul_lt_mul_iff_left₀ (show 0<40*(F:ℝ)^2 by positivity)).1 a

end MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.cross_digits
