import Migration.CrossRaw226
import Migration.FourierCenterCharacter

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
set_option maxHeartbeats 1500000

private theorem pair_add (v w : ℤ×ℤ) : add v w=v+w := rfl

def packedEntry (bits S T K : ℕ) (z : Mode) : ℤ×ℤ :=
  let v:=place bits ((z.space+K).toNat)*place bits ((z.time+T).toNat*S)
  (z.re*v,z.im*v)

theorem temporal_add (bits S T j : ℕ) (v w : ℤ×ℤ) :
    temporal bits S T j (v+w)=temporal bits S T j v+temporal bits S T j w := by
  ext <;> simp [temporal,mul_add]

private theorem fold_to_sum {A : Type} (l : List A) (f : A→ℤ×ℤ) :
    l.foldr (fun i y=>add (f i) y) (0,0)=(l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.map_cons,List.sum_cons,pair_add]

private theorem range_sum (n : ℕ) (f : ℕ→ℤ×ℤ) :
    ((List.range n).map f).sum=∑j∈Finset.range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.map_append,ih,Finset.sum_range_succ]

theorem fieldPack_cons (bits S T K : ℕ) (s : Spec) (a : Raw) (l : List Raw)
    (ht : a.time≤T) :
    fieldPack bits S T K s (a::l)=temporal bits S T a.time (stripTerm bits K s a)+
      fieldPack bits S T K s l := by
  simp only [fieldPack,fold_to_sum,range_sum]
  have eqn (j : ℕ) : temporal bits S T j (strip bits K j s (a::l))=
      (if j=a.time then temporal bits S T j (stripTerm bits K s a) else 0)+
      temporal bits S T j (strip bits K j s l) := by
    by_cases h : a.time=j
    · subst j
      change temporal _ _ _ _ (if a.time=a.time then _ else _)=_
      simp only [if_true]
      change temporal _ _ _ _ (add (stripTerm bits K s a) (strip bits K a.time s l))=_
      rw [pair_add,temporal_add]
    · simp [strip,List.foldr_cons,h,Ne.symm h]
  simp_rw [eqn]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp [Finset.mem_range,show a.time<T+1 by omega]

theorem packed_quadrant (bits S T K : ℕ) (s : Spec) (a : Raw)
    (ht : a.time≤T) (hx : a.space≤K) :
    ((a.signedModes (a.roundedPair s)).map (packedEntry bits S T K)).sum=
    temporal bits S T a.time (stripTerm bits K s a) := by
  have tpos : ((a.time:ℤ)+T).toNat=T+a.time := by omega
  have tneg : ((-(a.time:ℤ))+T).toNat=T-a.time := by omega
  have xpos : ((a.space:ℤ)+K).toNat=K+a.space := by omega
  have xneg : ((-(a.space:ℤ))+K).toNat=K-a.space := by omega
  by_cases t : a.time=0 <;> by_cases x : a.space=0
  all_goals
    simp only [Raw.signedModes,Raw.roundedPair,Mode.reflected,packedEntry,stripTerm,temporal,
      t,x,↓reduceIte,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,tpos,tneg,xpos,xneg,
      zero_add,Int.toNat_natCast,Nat.cast_zero,neg_zero,neg_neg]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add]
    all_goals ring

theorem fieldPack_signed (bits S T K : ℕ) (s : Spec) (l : List Raw)
    (ht : ∀a∈l,a.time≤T ∧ a.space≤K) :
    fieldPack bits S T K s l=((signedModes s l).map (packedEntry bits S T K)).sum := by
  induction l with
  | nil => simp [fieldPack,fold_to_sum,strip,temporal,signedModes]
  | cons a l ih =>
    have h:=ht a (by simp)
    rw [fieldPack_cons _ _ _ _ _ _ _ h.1,←packed_quadrant _ _ _ _ _ _ h.1 h.2,
      ih (fun b hb=>ht b (List.mem_cons_of_mem _ hb))]
    simp [signedModes,List.sum_append]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.fieldPack_signed
