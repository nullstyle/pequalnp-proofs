import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2915
namespace Winding2915

def spoke (h : Int) (t : Nat) : Fin 3 :=
  let q := (6 + 3*h).toNat
  ⟨(if t ≤ q then t else 2*q + 15 - t) % 3, Nat.mod_lt _ (by decide)⟩

def validSpoke (f : Nat → Fin 3) (h : Int) : Prop :=
  f 0 = 0 ∧ f 12 = 0 ∧ (∀ t < 12, f t ≠ f (t+1)) ∧
  (∑ t ∈ Finset.range 12, if ((f t).val+1) % 3 = (f (t+1)).val
    then (1 : Int) else -1) = 6*h

private theorem enumerateSpokes : ∀ a : Fin 5,
    let h : Int := a.val - 2
    spoke h 0 = 0 ∧ spoke h 12 = 0 ∧
    (∀ t : Fin 12, spoke h t.val ≠ spoke h (t.val+1)) ∧
    (∑ t ∈ Finset.range 12, if ((spoke h t).val+1) % 3 = (spoke h (t+1)).val
      then (1 : Int) else -1) = 6*h := by decide

theorem spokeOfBound {h : Int} (hl : -2 ≤ h) (hu : h ≤ 2) : validSpoke (spoke h) h := by
  let a : Fin 5 := ⟨(h+2).toNat, by omega⟩
  have ha : (a.val : Int) - 2 = h := by dsimp [a]; omega
  have hs := enumerateSpokes a
  dsimp only at hs
  rw [ha] at hs
  exact ⟨hs.1, hs.2.1, fun t ht => hs.2.2.1 ⟨t,ht⟩, hs.2.2.2⟩

theorem boundOfSpoke {h : Int} {f : Nat → Fin 3} (hf : validSpoke f h) : -2 ≤ h ∧ h ≤ 2 := by
  let weight (t : Nat) : Int := if ((f t).val+1) % 3 = (f (t+1)).val then 1 else -1
  have hlo : ∑ t ∈ Finset.range 12, (-1 : Int) ≤ ∑ t ∈ Finset.range 12, weight t := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [weight]
    split <;> decide
  have hhi : ∑ t ∈ Finset.range 12, weight t ≤ ∑ t ∈ Finset.range 12, (1 : Int) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [weight]
    split <;> decide
  have he : ∑ t ∈ Finset.range 12, weight t = 6*h := hf.2.2.2
  rw [he] at hlo hhi
  norm_num at hlo hhi
  omega

end Winding2915

namespace Winding2915

theorem sortedRises (a b c d : Int) (ha : a % 2 = c % 2) (hb : b % 2 = d % 2)
    (h1 : (b-a).natAbs ≤ 1) (h2 : (d-c).natAbs ≤ 1) :
    ((min b d - min a c = b-a ∧ max b d - max a c = d-c) ∨
     (min b d - min a c = d-c ∧ max b d - max a c = b-a)) := by
  have h1' : b-a ≤ 1 ∧ -1 ≤ b-a := by omega
  have h2' : d-c ≤ 1 ∧ -1 ≤ d-c := by omega
  by_cases hac : a ≤ c
  · by_cases hbd : b ≤ d
    · exact Or.inl (by simp [max_eq_right hac, min_eq_left hac, max_eq_right hbd, min_eq_left hbd])
    · have hca : a = c := by omega
      subst c
      exact Or.inr (by simp [min_eq_right (by omega : d ≤ b), max_eq_left (by omega : d ≤ b)])
  · by_cases hdb : d ≤ b
    · have hca : c ≤ a := by omega
      exact Or.inr (by simp [max_eq_left hca, min_eq_right hca, max_eq_left hdb, min_eq_right hdb])
    · omega

end Winding2915

namespace Winding2915

def Wall (k : Fin 4) (d : Int) : Prop :=
  if k = 0 then d.natAbs ≤ 1 else if k = 1 then d.natAbs = 1 else if k = 2 then d = 1 else d = 0

def Feasible {V X E : Type*} [Fintype E] [DecidableEq V] (B : Nat) (s : X) (port : V → X)
    (a b : E → X) (kind : E → Fin 4) (toll : E → Int → Nat) (S : Finset V) : Prop :=
  ∃ h : X → Int, h s = 0 ∧ (∀ v, h (port v) = if v ∈ S then 2 else 0) ∧
    (∀ i, -2 ≤ h i ∧ h i ≤ 2) ∧ (∀ e, Wall (kind e) (h (b e) - h (a e))) ∧
    (∑ e, toll e (h (b e)-h (a e))) ≤ B

def Link {X E : Type*} (a b : E → X) (k : E → Fin 4) (u v : X) : Prop :=
  ∃ e, k e ≠ 0 ∧ ((a e=u ∧ b e=v) ∨ (a e=v ∧ b e=u))

theorem relabelPaths {X Y E F : Type*} (p : X ≃ Y) (q : E ≃ F) (a b : E → X) (k : E → Fin 4) (u v : Y) :
    Relation.ReflTransGen (Link (fun e => p (a (q.symm e))) (fun e => p (b (q.symm e)))
      (fun e => k (q.symm e))) u v ↔ Relation.ReflTransGen (Link a b k) (p.symm u) (p.symm v) := by
  let rel := Link (fun e => p (a (q.symm e))) (fun e => p (b (q.symm e))) (fun e => k (q.symm e))
  have hxy (x y : X) : rel (p x) (p y) ↔ Link a b k x y := by
    simp only [rel, Link, Equiv.apply_eq_iff_eq]
    symm
    exact q.symm.surjective.exists
  constructor
  · intro hr
    apply Relation.ReflTransGen.lift (p := Link a b k) p.symm _ u v hr
    intro x y h
    apply (hxy _ _).mp
    simpa only [p.apply_symm_apply] using h
  · intro hr
    have hf := Relation.ReflTransGen.lift (p := rel) p (fun x y h => (hxy x y).mpr h) _ _ hr
    simpa only [Function.onFun, p.apply_symm_apply] using hf

theorem relabelFeasible {V X Y E F : Type*} [Fintype E] [Fintype F] [DecidableEq V]
    (p : X ≃ Y) (q : E ≃ F) (B : Nat) (s : X) (port : V → X) (a b : E → X) (k : E → Fin 4)
    (cost : E → Int → Nat) (S : Finset V) :
    Feasible B (p s) (fun v => p (port v)) (fun e => p (a (q.symm e))) (fun e => p (b (q.symm e)))
      (fun e => k (q.symm e)) (fun e => cost (q.symm e)) S ↔ Feasible B s port a b k cost S := by
  constructor
  · rintro ⟨h, hs, hp, hlim, he, hcost⟩
    refine ⟨fun i => h (p i), hs, hp, fun i => hlim _, fun e => ?_, ?_⟩
    · simpa only [q.symm_apply_apply] using he (q e)
    · rwa [q.symm.sum_comp (fun e => cost e (h (p (b e)) - h (p (a e))))] at hcost
  · rintro ⟨h, hs, hp, hlim, he, hcost⟩
    refine ⟨fun i => h (p.symm i), by simpa using hs, fun v => by simpa using hp v,
      fun i => hlim _, fun e => by simpa using he (q.symm e), ?_⟩
    simpa only [p.symm_apply_apply, q.symm.sum_comp (fun e => cost e (h (b e)-h (a e)))] using
      (show (∑ e : F, cost (q.symm e) (h (b (q.symm e)) - h (a (q.symm e)))) ≤ B by
        rwa [q.symm.sum_comp (fun e => cost e (h (b e)-h (a e)))])

theorem physicalIff {V X E : Type*} [Fintype E] [DecidableEq V] (B : Nat) (s : X) (port : V → X)
    (a b : E → X) (k : E → Fin 4) (cost : E → Int → Nat) (S : Finset V) :
    (∃ (h : X → Int) (f : X → Nat → Fin 3) (mid : E → Fin 3), h s = 0 ∧
      (∀ v, h (port v) = if v ∈ S then 2 else 0) ∧ (∀ i, validSpoke (f i) (h i)) ∧
      (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧ Wall (k e) (h (b e)-h (a e))) ∧
      (∑ e, cost e (h (b e)-h (a e))) ≤ B) ↔ Feasible B s port a b k cost S := by
  constructor
  · rintro ⟨h, f, _, hs, hp, hf, he, hc⟩
    exact ⟨h, hs, hp, fun i => boundOfSpoke (hf i), fun e => (he e).2.2, hc⟩
  · rintro ⟨h, hs, hp, hlim, he, hc⟩
    have hv (i : X) := spokeOfBound (hlim i).1 (hlim i).2
    refine ⟨h, fun i => spoke (h i), fun _ => 1, hs, hp, hv, fun e => ?_, hc⟩
    dsimp only
    rw [(hv (a e)).2.1, (hv (b e)).2.1]
    exact ⟨by decide, by decide, he e⟩

end Winding2915

namespace Trie
open Finset
private theorem combine {n B : ℕ} {H : Type*} (cost : H → ℕ) (meet : H → H → H)
    (marks : H → Fin n → Bool → Prop)
    (keep : ∀ h k i b,marks h i b → marks k i b → marks (meet h k) i b)
    (charge : ∀ h k i,marks h i false → marks k i true → cost (meet h k)+(B+1)≤cost h+cost k)
    (A : Finset (Fin n → Bool)) (pos : A.Nonempty)
    (wit : ∀ w∈A, ∃ h,cost h≤B ∧ ∀ i,marks h i (w i)) :
    ∃ h, cost h+A.card≤B+1 ∧ ∀ i b,(∀ w∈A,w i=b) → marks h i b := by
  classical
  by_cases small : A.card≤1
  · obtain ⟨w,hw⟩ := pos
    obtain ⟨h,ch,sw⟩ := wit w hw
    refine ⟨h,by omega,?_⟩
    intro i b hb
    rw [←hb w hw]
    exact sw i
  have many : 1<A.card := by omega
  obtain ⟨w,hw,z,hz,wz⟩ := Finset.one_lt_card.mp many
  obtain ⟨i,split⟩ : ∃ i,w i≠z i := by
    by_contra! h
    exact wz (funext h)
  let side (b : Bool) := A.filter (fun x => x i=b)
  have inside (b : Bool) : side b ⊆ A := Finset.filter_subset _ _
  have onSide {b : Bool} {x} : x∈side b ↔ x∈A ∧ x i=b := Finset.mem_filter
  have non (b : Bool) : (side b).Nonempty := by
    by_cases e : w i=b
    · exact ⟨w,onSide.mpr ⟨hw,e⟩⟩
    · have d : z i = b := by cases h : w i <;> cases k : z i <;> cases b <;> simp_all
      exact ⟨z,onSide.mpr ⟨hz,d⟩⟩
  have dis : Disjoint (side false) (side true) := by
    exact disjoint_left.mpr (fun x hx hy => Bool.false_ne_true ((onSide.mp hx).2.symm.trans (onSide.mp hy).2))
  have whole : side false ∪ side true=A := by
    ext x
    rw [mem_union,onSide,onSide]
    cases x i <;> simp
  have cards := card_union_of_disjoint dis
  rw [whole] at cards
  have lpos := card_pos.mpr (non false)
  have rpos := card_pos.mpr (non true)
  have sml : (side false).card < A.card := by omega
  have smr : (side true).card < A.card := by omega
  obtain ⟨l,lc,ls⟩ := combine cost meet marks keep charge (side false) (non false) (fun x hx => wit x (inside _ hx))
  obtain ⟨r,rc,rs⟩ := combine cost meet marks keep charge (side true) (non true) (fun x hx => wit x (inside _ hx))
  have both := charge l r i (ls i false (fun x hx => (onSide.mp hx).2)) (rs i true (fun x hx => (onSide.mp hx).2))
  refine ⟨meet l r,by omega,?_⟩
  intro j b expr
  exact keep l r j b (ls j b (fun x hx => expr x (inside _ hx))) (rs j b (fun x hx => expr x (inside _ hx)))
termination_by A.card
decreasing_by all_goals first | exact sml | exact smr

theorem count {n B : ℕ} {H : Type*} (cost : H→ℕ) (meet : H→H→H)
    (marks : H→Fin n→Bool→Prop) (A : Finset (Fin n→Bool))
    (wit : ∀ w∈A, ∃ h,cost h≤B ∧ ∀ i,marks h i (w i))
    (keep : ∀ h k i b,marks h i b → marks k i b → marks (meet h k) i b)
    (charge : ∀ h k i,marks h i false → marks k i true → cost (meet h k)+(B+1)≤cost h+cost k) :
    A.card≤B+1 := by
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h]
  · obtain ⟨z,cz,_⟩ := combine cost meet marks keep charge A h wit
    omega
end Trie

namespace Slots

open scoped Classical

theorem pack {W I J : Type*} [Fintype I] [Fintype J] (A : Finset W)
    (bound : A.card ≤ Fintype.card I * Fintype.card J) :
    ∃ slots : I → J → Option W, ∀ w, w ∈ A ↔ ∃ i j, slots i j = some w := by
  classical
  have lim : Fintype.card ↥A ≤ Fintype.card (I × J) := by simpa using bound
  let enc (x : A) : I × J := (Fintype.equivFin (I × J)).symm
    ⟨((Fintype.equivFin A) x).val, Nat.lt_of_lt_of_le ((Fintype.equivFin A) x).isLt lim⟩
  have inj : Function.Injective enc := by
    intro x y eq
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    have h := congrArg (fun p => ((Fintype.equivFin (I × J)) p).val) eq
    simpa only [enc, Equiv.apply_symm_apply] using h
  let slots (i : I) (j : J) : Option W :=
    if h : ∃ w : A, enc w = (i,j) then some h.choose.val else none
  refine ⟨slots, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    let v : A := ⟨w, hw⟩
    have h : ∃ z : A, enc z = ((enc v).1,(enc v).2) := ⟨v, rfl⟩
    refine ⟨(enc v).1, (enc v).2, ?_⟩
    dsimp only [slots]
    rw [dite_eq_left h]
    exact congrArg (fun z : A => some (z : W)) (inj h.choose_spec)
  · rintro ⟨i, j, h⟩
    dsimp only [slots] at h
    split at h
    next p =>
      exact (Option.some.inj h) ▸ p.choose.property
    next => contradiction

theorem sumBad_le_iff {B : ℕ} (ok : Fin (B + 1) → Prop) [DecidablePred ok] :
    (∑ j, if ok j then (0 : ℕ) else 1) ≤ B ↔ ∃ j, ok j := by
  classical
  constructor
  · intro hb
    by_contra! hn
    simp [hn] at hb
  · rintro ⟨j, hj⟩
    have eq : (∑ a, if ok a then (0 : ℕ) else 1) =
        (Finset.univ.filter fun a => ¬ok a).card := by
      calc
        _ = ∑ a, if ¬ok a then (1 : ℕ) else 0 := by simp
        _ = _ := by rw [Finset.sum_boole]; rfl
    have sub : (Finset.univ.filter fun a => ¬ok a) ⊆ Finset.univ.erase j := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      exact (Finset.mem_filter.mp ha).2 (h ▸ hj)
    rw [eq]
    exact (Finset.card_le_card sub).trans (by simp)

theorem program {n r B : ℕ} (A : Finset (Fin n → Bool)) (bound : A.card ≤ 2^r*(B+1)) :
    ∃ contents : (Fin r → Bool) → Fin (B+1) → Option (Fin n → Bool),
      ∀ S : Finset (Fin n × Bool),
        (∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2) ↔ ∃ a,
          (∑ j, if ∃ w, contents a j = some w ∧ ∀ v ∈ S, w v.1 = v.2 then (0 : ℕ) else 1) ≤ B := by
  classical
  obtain ⟨slots, hslots⟩ := pack (I := Fin r → Bool) (J := Fin (B+1)) A (by simpa using bound)
  refine ⟨slots, fun S => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, good⟩
    obtain ⟨a,j,e⟩ := (hslots w).mp hw
    exact ⟨a, (sumBad_le_iff (fun j => ∃ w, slots a j = some w ∧ ∀ v ∈ S, w v.1 = v.2)).mpr ⟨j,w,e,good⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨j,w,e,good⟩ := (sumBad_le_iff (fun j => ∃ w, slots a j = some w ∧ ∀ v ∈ S, w v.1 = v.2)).mp ha
    exact ⟨w, (hslots w).mpr ⟨a,j,e⟩, good⟩

end Slots

namespace Upper

abbrev V (n : Nat) := Fin n × Bool
abbrev W (n : Nat) := Fin n → Bool

def Target {n} (A : Finset (W n)) (S : Finset (V n)) : Prop :=
  ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2

def Cycle (x : Int) (f : Nat → Fin 3) : Prop :=
  f 0 = 0 ∧ f 12 = 0 ∧ (∀ t < 12, f t ≠ f (t+1)) ∧
    (∑ t ∈ Finset.range 12, if ((f t).val+1) % 3 = (f (t+1)).val
      then (1 : Int) else -1) = 6*x

def Wall (kind : Fin 4) (d : Int) : Prop :=
  if kind = 0 then d.natAbs ≤ 1 else if kind = 1 then d.natAbs = 1
  else if kind = 2 then d = 1 else d = 0

def Models {n N q} (B : Nat) (s : Fin N) (port : V n → Fin N)
    (a b : Fin q → Fin N) (kind : Fin q → Fin 4)
    (toll : Fin q → Int → Nat) (S : Finset (V n)) : Prop :=
  ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
    h s = 0 ∧ (∀ v, h (port v) = (if v ∈ S then 2 else 0)) ∧
    (∀ i, Cycle (h i) (f i)) ∧
    (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧ Wall (kind e) (h (b e)-h (a e))) ∧
    (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ B

def Link {N q} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (u v : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))

def Host {n N q} (r : Nat) (s : Fin N) (port : V n → Fin N)
    (a b : Fin q → Fin N) (kind : Fin q → Fin 4) : Prop :=
  Function.Injective port ∧ (∀ i, port i ≠ s) ∧
  ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
    ∀ u v, Relation.ReflTransGen (Link a b kind) u v ↔ group u = group v

def Raw {n N q} (s : Fin N) (port : V n → Fin N) (a b : Fin q → Fin N)
    (kind : Fin q → Fin 4) (h : Fin N → Int) : Prop :=
  h s = 0 ∧ (∀ v, h (port v) = 0 ∨ h (port v) = 2) ∧
    (∀ i, ∃ f, Cycle (h i) f) ∧ ∀ e, Wall (kind e) (h (b e) - h (a e))

def Fee {N q} (a b : Fin q → Fin N) (toll : Fin q → Int → Nat) (h : Fin N → Int) :=
  ∑ e : Fin q, toll e (h (b e)-h (a e))

noncomputable def req {n N} (port : V n → Fin N) (h : Fin N → Int) :=
  Finset.univ.filter fun v => h (port v) = 2

theorem models_raw {n N q B} {s : Fin N} {port : V n → Fin N}
    {a b : Fin q → Fin N} {kind : Fin q → Fin 4} {toll : Fin q → Int → Nat} {S}
    (hm : Models B s port a b kind toll S) :
    ∃ h, Raw s port a b kind h ∧ Fee a b toll h ≤ B ∧ ∀ v ∈ S, h (port v) = 2 := by
  obtain ⟨h,f,_,hs,hp,hf,hw,hc⟩ := hm
  refine ⟨h, ⟨hs, fun v => ?_, fun i => ⟨f i,hf i⟩, fun e => (hw e).2.2⟩,hc,?_⟩
  · rw [hp v]; split <;> simp
  · intro v hv; simp [hp v,hv]

theorem raw_models {n N q B} {s : Fin N} {port : V n → Fin N}
    {a b : Fin q → Fin N} {kind : Fin q → Fin 4} {toll : Fin q → Int → Nat} {h}
    (hr : Raw s port a b kind h) (hc : Fee a b toll h ≤ B) :
    Models B s port a b kind toll (req port h) := by
  classical
  obtain ⟨hs,hp,hf,hw⟩ := hr
  choose f hf using hf
  refine ⟨h,f,fun _ => 1,hs,?_,hf,fun e => ⟨?_,?_,hw e⟩,hc⟩
  · intro v
    rcases hp v with hz|ht
    · simp [req,hz]
    · simp [req,ht]
  · rw [(hf (a e)).2.1]; exact (by decide : (1:Fin 3) ≠ 0)
  · rw [(hf (b e)).2.1]; exact (by decide : (1:Fin 3) ≠ 0)

theorem wall_bounds {k : Fin 4} {d : Int} (hw : Wall k d) : -1 ≤ d ∧ d ≤ 1 := by
  fin_cases k <;> simp [Wall] at hw <;> omega

theorem wall_parity {k : Fin 4} (hk : k ≠ 0) {x y : Int} (hx : Wall k x) (hy : Wall k y) :
    x % 2 = y % 2 := by
  fin_cases k <;> simp_all [Wall]; omega

end Upper

namespace Upper

noncomputable def rep {N r} (s : Fin N) (group : Fin N → Fin (r+1)) (j : Fin r) : Fin N :=
  if h : ∃ u, group u = j.succ then h.choose else s

noncomputable def profile {N r} (s : Fin N) (group : Fin N → Fin (r+1)) (h : Fin N → Int) :
    Fin r → Bool := fun j => decide (h (rep s group j) % 2 = 1)

theorem along {n N q} {s : Fin N} {port : V n → Fin N} {a b : Fin q → Fin N}
    {kind : Fin q → Fin 4} {h g} (hh : Raw s port a b kind h) (hg : Raw s port a b kind g)
    {u v} (path : Relation.ReflTransGen (Link a b kind) u v) (hp : h u % 2 = g u % 2) :
    h v % 2 = g v % 2 := by
  induction path with
  | refl => exact hp
  | tail _ step ih =>
    obtain ⟨e,hn,step⟩ := step
    have w := wall_parity hn (hh.2.2.2 e) (hg.2.2.2 e)
    rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem all_parity {n N q r} {s : Fin N} {port : V n → Fin N} {a b : Fin q → Fin N}
    {kind : Fin q → Fin 4} {group : Fin N → Fin (r+1)} (zero : group s = 0)
    (conn : ∀ u v, Relation.ReflTransGen (Link a b kind) u v ↔ group u = group v)
    {h g} (hh : Raw s port a b kind h) (hg : Raw s port a b kind g)
    (eq : profile s group h = profile s group g) :
    ∀ v, h v % 2 = g v % 2 := by
  intro v
  by_cases z : group v = 0
  · exact along hh hg ((conn s v).2 (zero.trans z.symm)) (by rw [hh.1,hg.1])
  · obtain ⟨j,hj⟩ := Fin.eq_succ_of_ne_zero z
    have ex : ∃ u, group u = j.succ := ⟨v,hj⟩
    have gr : group (rep s group j) = j.succ := by simpa [rep,ex] using ex.choose_spec
    have ep := congrFun eq j
    change decide (h (rep s group j) % 2 = 1) = decide (g (rep s group j) % 2 = 1) at ep
    have ep' : (h (rep s group j) % 2 = 1) ↔ (g (rep s group j) % 2 = 1) := by simpa only [decide_eq_decide] using ep
    exact along hh hg ((conn _ _).2 (gr.trans hj.symm)) (by omega)

end Upper

namespace Upper

theorem sorted {n N q} {s : Fin N} {port : V n → Fin N} {a b : Fin q → Fin N}
    {kind : Fin q → Fin 4} (toll : Fin q → Int → Nat)
    {h g} (hh : Raw s port a b kind h) (hg : Raw s port a b kind g)
    (par : ∀ v, h v % 2 = g v % 2) :
    Raw s port a b kind (fun v => min (h v) (g v)) ∧
    Raw s port a b kind (fun v => max (h v) (g v)) ∧
    Fee a b toll (fun v => min (h v) (g v)) +
      Fee a b toll (fun v => max (h v) (g v)) = Fee a b toll h + Fee a b toll g := by
  let lo := fun v => min (h v) (g v)
  let hi := fun v => max (h v) (g v)
  have wall (e : Fin q) := Winding2915.sortedRises (h (a e)) (h (b e)) (g (a e)) (g (b e))
    (par _) (par _) (by have := wall_bounds (hh.2.2.2 e); omega)
    (by have := wall_bounds (hg.2.2.2 e); omega)
  have raw (f : Fin N → Int) (choice : ∀ v, f v = h v ∨ f v = g v)
      (rise : ∀ e, f (b e)-f (a e) = h (b e)-h (a e) ∨
        f (b e)-f (a e) = g (b e)-g (a e)) : Raw s port a b kind f := by
    refine ⟨?_,fun v => ?_,fun v => ?_,fun e => ?_⟩
    · rcases choice s with hl|hr
      · exact hl.trans hh.1
      · exact hr.trans hg.1
    · rcases choice (port v) with hl|hr
      · rw [hl]; exact hh.2.1 v
      · rw [hr]; exact hg.2.1 v
    · rcases choice v with hl|hr
      · rw [hl]; exact hh.2.2.1 v
      · rw [hr]; exact hg.2.2.1 v
    · rcases rise e with hl|hr
      · rw [hl]; exact hh.2.2.2 e
      · rw [hr]; exact hg.2.2.2 e
  refine ⟨raw lo (fun v => min_choice ..) (fun e => (wall e).imp And.left And.left),
    raw hi (fun v => max_choice ..) (fun e => ((wall e).imp And.right And.right).symm), ?_⟩
  unfold Fee
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases wall e with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  · rw [l,r,Nat.add_comm]

theorem meet_profile {N r} {s : Fin N} {group : Fin N → Fin (r+1)} {h g : Fin N → Int}
    (same : profile s group h = profile s group g) :
    profile s group (fun v => min (h v) (g v)) = profile s group h := by
  funext j
  have e := congrFun same j
  unfold profile at *
  rcases min_choice (h (rep s group j)) (g (rep s group j)) with z|z
  · simp [z]
  · simpa [z] using e.symm

end Upper

namespace Upper

theorem bound (n r B N q : Nat) (s : Fin N) (port : V n → Fin N) (a b : Fin q → Fin N)
    (kind : Fin q → Fin 4) (host : Host r s port a b kind) (toll : Fin q → Int → Nat)
    (A : Finset (W n)) (same : ∀ S, Models B s port a b kind toll S ↔ Target A S) :
    A.card ≤ 2^r*(B+1) := by
  classical
  obtain ⟨_,_,group,gs,_,conn⟩ := host
  let marks (h : Fin N → Int) (i : Fin n) (bit : Bool) := h (port (i,bit)) = 2
  let family (p : Fin r → Bool) := A.filter fun w =>
    ∃ h, Raw s port a b kind h ∧ profile s group h = p ∧
      Fee a b toll h ≤ B ∧ ∀ i, marks h i (w i)
  have cover : A ⊆ Finset.univ.biUnion family := by
    intro w hw
    let S : Finset (V n) := Finset.univ.filter fun v => w v.1 = v.2
    have ok : Target A S := ⟨w,hw,fun v hv => (Finset.mem_filter.mp hv).2⟩
    obtain ⟨h,hr,hb,mark⟩ := models_raw ((same S).2 ok)
    exact Finset.mem_biUnion.mpr ⟨profile s group h,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hw,h,hr,rfl,hb, fun i => mark (i,w i) (by simp [S])⟩⟩
  have cap (p : Fin r → Bool) : (family p).card ≤ B+1 := by
    let H := {h : Fin N → Int // Raw s port a b kind h ∧ profile s group h = p}
    have merged (h g : H) := sorted toll h.2.1 g.2.1
      (all_parity gs conn h.2.1 g.2.1 (h.2.2.trans g.2.2.symm))
    let meet (h g : H) : H := ⟨fun v => min (h.val v) (g.val v), (merged h g).1,
      (meet_profile (h.2.2.trans g.2.2.symm)).trans h.2.2⟩
    refine Trie.count (fun h : H => Fee a b toll h.val) meet (fun h => marks h.val) (family p) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_,h,hr,hp,hc,hslots⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨h,hr,hp⟩,hc,hslots⟩
    · intro h g i bit hl hr
      change min (h.val (port (i,bit))) (g.val (port (i,bit))) = 2
      change h.val (port (i,bit)) = 2 at hl
      change g.val (port (i,bit)) = 2 at hr
      rw [hl,hr,min_self]
    · intro h g i hl hr
      let hi := fun v => max (h.val v) (g.val v)
      have too : B < Fee a b toll hi := by
        by_contra! cheap
        have ok := (same (req port hi)).1 (raw_models (merged h g).2.1 cheap)
        obtain ⟨w,_,sat⟩ := ok
        have on (bit : Bool) (yes : hi (port (i,bit)) = 2) : w i = bit :=
          sat (i,bit) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
        have z : w i = false := on false (by
          change max (h.val (port (i,false))) (g.val (port (i,false))) = 2
          change h.val (port (i,false)) = 2 at hl
          rcases g.2.1.2.1 (i,false) with e|e <;> rw [hl,e] <;> decide)
        have o : w i = true := on true (by
          change max (h.val (port (i,true))) (g.val (port (i,true))) = 2
          change g.val (port (i,true)) = 2 at hr
          rcases h.2.1.2.1 (i,true) with e|e <;> rw [hr,e] <;> decide)
        simp [z] at o
      have eq : Fee a b toll (meet h g).val + Fee a b toll hi =
          Fee a b toll h.val + Fee a b toll g.val := (merged h g).2.2
      omega
  calc
    A.card ≤ (Finset.univ.biUnion family).card := Finset.card_le_card cover
    _ ≤ ∑ p : Fin r → Bool, (family p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin r → Bool, (B+1) := Finset.sum_le_sum fun p _ => cap p
    _ = 2^r*(B+1) := by simp

end Upper

namespace SlotHost
abbrev Port (n : ℕ) := Fin n × Bool
abbrev Addr (r : ℕ) := Fin r → Bool
abbrev Slots (n r B : ℕ) := Addr r → Fin (B+1) → Option (Fin n → Bool)

inductive Node (n r B : ℕ)
  | anchor | low | high
  | port (v : Port n) | pin (v : Port n)
  | rail (t : Fin r) (b : Bool)
  | chain (a : Addr r) (t : Fin r)
  | hidden (a : Addr r) (t : Fin r)
  | tie (a : Addr r) (t : Fin r)
  | slot (a : Addr r) (j : Fin (B+1))
  | mid (a : Addr r) (j : Fin (B+1)) (v : Option (Port n))
  | fee (a : Addr r) (j : Fin (B+1))
  deriving DecidableEq, Fintype

inductive Edge (n r B : ℕ)
  | anchorLow | anchorHigh
  | anchorPin (v : Port n) | pinPort (v : Port n)
  | railBound (t : Fin r) (b : Bool) | railFlip (t : Fin r)
  | anchorChain (a : Addr r) (t : Fin r)
  | enter (a : Addr r) (t : Fin r) | exit (a : Addr r) (t : Fin r)
  | tieL (a : Addr r) (t : Fin r) | tieR (a : Addr r) (t : Fin r)
  | anchorSlot (a : Addr r) (j : Fin (B+1))
  | testL (a : Addr r) (j : Fin (B+1)) (v : Option (Port n))
  | testR (a : Addr r) (j : Fin (B+1)) (v : Option (Port n))
  | feeL (a : Addr r) (j : Fin (B+1))
  | feeR (a : Addr r) (j : Fin (B+1))
  deriving DecidableEq, Fintype

variable {n r B : ℕ}
def flag (a : Addr r) : Fin (r+1) → Node n r B := Fin.cases .low (.chain a)
def input : Option (Port n) → Node n r B
  | none => .high
  | some v => .pin v

def src : Edge n r B → Node n r B
  | .anchorLow => .low
  | .anchorHigh | .anchorPin _ | .railBound _ _ | .anchorChain _ _ | .anchorSlot _ _ => .anchor
  | .pinPort v => .pin v
  | .railFlip t => .rail t false
  | .enter a t => flag a t.castSucc
  | .exit a t => .hidden a t
  | .tieL a t => .rail t (a t)
  | .tieR a t => .tie a t
  | .testL _ _ v => input v
  | .testR a j v => .mid a j v
  | .feeL a j => .slot a j
  | .feeR a j => .fee a j

def dst : Edge n r B → Node n r B
  | .anchorLow => .anchor
  | .anchorHigh => .high
  | .anchorPin v => .pin v
  | .pinPort v => .port v
  | .railBound t b => .rail t b
  | .railFlip t => .rail t true
  | .anchorChain a t | .exit a t => .chain a t
  | .enter a t | .tieR a t => .hidden a t
  | .tieL a t => .tie a t
  | .anchorSlot a j | .testR a j _ => .slot a j
  | .testL a j v => .mid a j v
  | .feeL a j => .fee a j
  | .feeR a _ => flag a (Fin.last r)

def kind : Edge n r B → Fin 4
  | .anchorLow | .anchorHigh | .pinPort _ => 2
  | .railBound _ _ | .enter _ _ | .exit _ _ => 0
  | _ => 1

def grp : Node n r B → Fin (r+1)
  | .rail t _ | .hidden _ t | .tie _ t => t.succ
  | _ => 0

def walls (h : Node n r B → ℤ) (e : Edge n r B) : Prop :=
  let d := h (dst e) - h (src e)
  if kind e=0 then d.natAbs ≤ 1 else if kind e=1 then d.natAbs=1 else if kind e=2 then d=1 else d=0

def active (word : Option (Fin n→Bool)) (v : Option (Port n)) : Bool :=
  match word,v with
  | none,none => true
  | some w,some p => decide (w p.1 ≠ p.2)
  | _,_ => false

def toll (T : Slots n r B) (e : Edge n r B) (d : ℤ) : ℕ :=
  match e with
  | .testL a j v => if active (T a j) v && decide (d < 0) then B+1 else 0
  | .feeL _ _ => if d < 0 then 1 else 0
  | _ => 0

def valid (T : Slots n r B) (S : Finset (Port n)) : Prop :=
  ∃ h : Node n r B → ℤ, h .anchor=0 ∧
    (∀ v, h (.port v) = if v∈S then 2 else 0) ∧
    (∀ i, -2 ≤ h i ∧ h i ≤ 2) ∧ (∀ e, walls h e) ∧
    (∑ e : Edge n r B, toll T e (h (dst e)-h (src e))) ≤ B

def compatible (w : Option (Fin n→Bool)) (S : Finset (Port n)) : Prop :=
  ∃ z, w = some z ∧ ∀ p∈S, z p.1=p.2
end SlotHost

namespace SlotHost

theorem nodeCard (n r B : Nat) : Fintype.card (Node n r B) ≤ 64*(n+1)*(r+B+2)*(2^r+1) := by
  rw [Fintype.card_congr (Node.proxyTypeEquiv n r B).symm]
  simp [Addr, Port]
  ring_nf
  omega

theorem edgeCard (n r B : Nat) : Fintype.card (Edge n r B) ≤ 64*(n+1)*(r+B+2)*(2^r+1) := by
  rw [Fintype.card_congr (Edge.proxyTypeEquiv n r B).symm]
  simp [Addr, Port]
  ring_nf
  omega

end SlotHost

namespace SlotHost
variable {n r B : ℕ}
private abbrev Lk := Winding2915.Link (@src n r B) dst kind
private abbrev Path := Relation.ReflTransGen (@Lk n r B)

private theorem step (e : Edge n r B) (h : kind e ≠ 0) : Path (src e) (dst e) :=
  .single ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

private theorem back (e : Edge n r B) (h : kind e ≠ 0) : Path (dst e) (src e) :=
  .single ⟨e,h,Or.inr ⟨rfl,rfl⟩⟩

private def hub : Fin (r+1) → Node n r B := Fin.cases .anchor (fun t => .rail t false)

private theorem onRail (t : Fin r) (b : Bool) : @Path n r B (.rail t false) (.rail t b) := by
  cases b
  · exact .refl
  · exact step (.railFlip t) (by change (1 : Fin 4) ≠ 0; decide)

private theorem toNode (v : Node n r B) : Path (hub (grp v)) v := by
  cases v with
  | anchor => exact .refl
  | low => exact back .anchorLow (by simp [kind])
  | high => exact step .anchorHigh (by simp [kind])
  | port p => exact (step (.anchorPin p) (by simp [kind])).trans (step (.pinPort p) (by simp [kind]))
  | pin p => exact step (.anchorPin p) (by simp [kind])
  | rail t b => exact onRail t b
  | chain a t => exact step (.anchorChain a t) (by simp [kind])
  | hidden a t =>
    exact ((onRail t (a t)).trans (step (.tieL a t) (by simp [kind]))).trans (step (.tieR a t) (by simp [kind]))
  | tie a t => exact (onRail t (a t)).trans (step (.tieL a t) (by simp [kind]))
  | slot a j => exact step (.anchorSlot a j) (by simp [kind])
  | mid a j v => exact (step (.anchorSlot a j) (by simp [kind])).trans (back (.testR a j v) (by simp [kind]))
  | fee a j => exact (step (.anchorSlot a j) (by simp [kind])).trans (step (.feeL a j) (by simp [kind]))

private theorem eqGroups (e : Edge n r B) (hk : kind e ≠ 0) : grp (src e) = grp (dst e) := by
  have ff (a : Addr r) (i : Fin (r+1)) : grp (flag (n:=n) (B:=B) a i) = 0 := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have ii (p : Option (Port n)) : grp (input (r:=r) (B:=B) p) = 0 := by cases p <;> rfl
  cases e <;> simp_all [src, dst, grp, kind]

private theorem reversePath {u v : Node n r B} (p : Path u v) : Path v u := by
  induction p with
  | refl => exact .refl
  | tail _ lk ih =>
    obtain ⟨e,he,h⟩ := lk
    have s : Path _ _ := Relation.ReflTransGen.single
      (show Lk _ _ from ⟨e,he,h.elim (fun z => Or.inr z) (fun z => Or.inl z)⟩)
    exact s.trans ih

theorem pathGroup (u v : Node n r B) : Relation.ReflTransGen (Winding2915.Link src dst kind) u v ↔
    grp u = grp v := by
  constructor
  · intro p
    induction p with
    | refl => rfl
    | tail _ lk ih =>
      obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := lk
      · exact ih.trans (eqGroups e he)
      · exact ih.trans (eqGroups e he).symm
  · intro g
    have a := reversePath (toNode u)
    rw [g] at a
    exact a.trans (toNode v)

end SlotHost

namespace SlotHost
open Finset
open scoped Classical
variable {n r B : ℕ}

def signBit (b : Bool) : ℤ := if b then 1 else -1
def sideBit (b : Bool) : ℤ := if b then 1 else 0
def goMid (x y : Bool) : ℤ := if x && !y then 0 else signBit x+1
theorem midFacts (x y : Bool) :
    -2 ≤ goMid x y ∧ goMid x y ≤ 2 ∧
    (goMid x y-signBit x).natAbs=1 ∧ (signBit y-goMid x y).natAbs=1 ∧
    (goMid x y-signBit x < 0 ↔ x=true ∧ y=false) := by cases x <;> cases y <;> decide

theorem signFacts (x : Bool) : -2 ≤ signBit x ∧ signBit x ≤ 2 ∧ (signBit x).natAbs=1 := by
  cases x <;> decide

noncomputable def sourceBit (S : Finset (Port n)) : Option (Port n) → Bool
  | none => true | some p => decide (p∈S)

noncomputable def missed (a g : Addr r) (i : ℕ) : Bool :=
  decide (∃ t : Fin r, t.val < i ∧ a t ≠ g t)

theorem missed_zero (a g : Addr r) : missed a g 0=false := by simp [missed]
theorem missed_step (a g : Addr r) (t : Fin r) (h : a t = g t) :
    missed a g (t.val+1) = missed a g t.val := by
  unfold missed
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj,ne⟩
    exact ⟨j,by
      by_contra bigger
      have eq : j=t := Fin.ext (by omega)
      exact ne (eq ▸ h),ne⟩
  · rintro ⟨j,hj,ne⟩
    exact ⟨j,by omega,ne⟩

theorem missed_last (a g : Addr r) : missed a g r = decide (a≠g) := by
  unfold missed
  congr 1
  apply propext
  constructor
  · rintro ⟨j,_,ne⟩ rfl
    exact ne rfl
  · intro ne
    by_contra! h
    exact ne (funext fun j => h j j.isLt)

noncomputable def bad (T : Slots n r B) (S : Finset (Port n)) (a : Addr r) (j : Fin (B+1)) : Bool :=
  decide (¬compatible (T a j) S)

noncomputable def forwardH (T : Slots n r B) (S : Finset (Port n)) (g : Addr r) : Node n r B → ℤ
  | .anchor => 0 | .low => -1 | .high => 1
  | .port v => if v∈S then 2 else 0
  | .pin v => signBit (decide (v∈S))
  | .rail t b => sideBit (decide (b=g t))
  | .chain a t => signBit (missed a g (t.val+1))
  | .hidden a t => if a t=g t then signBit (missed a g t.val) else 0
  | .tie a t => if a t=g t then 0 else 1
  | .slot a j => signBit (bad T S a j)
  | .mid a j v => goMid (sourceBit S v) (bad T S a j)
  | .fee a j => goMid (bad T S a j) (missed a g r)

theorem forward_flag (T : Slots n r B) (S : Finset (Port n)) (g a : Addr r) (i : Fin (r+1)) :
    forwardH T S g (flag a i) = signBit (missed a g i.val) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flag,forwardH,missed_zero,signBit]
  · rfl

theorem forward_input (T : Slots n r B) (S : Finset (Port n)) (g : Addr r) (v : Option (Port n)) :
    forwardH T S g (input v)=signBit (sourceBit S v) := by cases v <;> rfl

theorem forward_range (T : Slots n r B) (S : Finset (Port n)) (g : Addr r) (i : Node n r B) :
    -2 ≤ forwardH T S g i ∧ forwardH T S g i ≤ 2 := by
  cases i with
  | anchor | low | high => norm_num [forwardH]
  | port v => by_cases hv : v∈S <;> simp [forwardH,hv]
  | pin v | chain _ v => exact ⟨(signFacts _).1,(signFacts _).2.1⟩
  | slot _ _ => exact ⟨(signFacts _).1,(signFacts _).2.1⟩
  | rail t b => by_cases h : b=g t <;> simp [forwardH,sideBit,h]
  | hidden a t =>
    by_cases h : a t=g t
    · simpa [forwardH,h] using And.intro (signFacts (missed a g t.val)).1 (signFacts (missed a g t.val)).2.1
    · simp [forwardH,h]
  | tie a t => by_cases h : a t=g t <;> simp [forwardH,h]
  | mid a j v | fee a j => exact ⟨(midFacts _ _).1,(midFacts _ _).2.1⟩

private theorem bitsDiffer (x : Bool) : (sideBit (decide (true=x))-sideBit (decide (false=x))).natAbs=1 := by
  cases x <;> decide

theorem forward_walls (T : Slots n r B) (S : Finset (Port n)) (g : Addr r) (e : Edge n r B) :
    walls (forwardH T S g) e := by
  cases e with
  | anchorLow | anchorHigh => norm_num [walls,kind,src,dst,forwardH]
  | anchorPin v => simpa [walls,kind,src,dst,forwardH] using (signFacts (decide (v∈S))).2.2
  | pinPort v => by_cases h : v∈S <;> simp [walls,kind,src,dst,forwardH,signBit,h]
  | railBound t b => by_cases h : b=g t <;> simp [walls,kind,src,dst,forwardH,sideBit,h]
  | railFlip t => exact bitsDiffer (g t)
  | anchorChain a t =>
    simpa [walls,kind,src,dst,forwardH] using (signFacts (missed a g (t.val+1))).2.2
  | enter a t =>
    change ((if a t=g t then signBit (missed a g t.val) else 0)-forwardH T S g (flag a t.castSucc)).natAbs ≤ 1
    rw [forward_flag]
    by_cases h : a t=g t
    · simp [h]
    · simp [h,(signFacts _).2.2]
  | exit a t =>
    by_cases h : a t=g t
    · simp [walls,kind,src,dst,forwardH,h,missed_step a g t h]
    · simp [walls,kind,src,dst,forwardH,h,(signFacts _).2.2]
  | tieL a t => by_cases h : a t=g t <;> simp [walls,kind,src,dst,forwardH,sideBit,h]
  | tieR a t =>
    by_cases h : a t=g t <;> simp [walls,kind,src,dst,forwardH,h,(signFacts _).2.2]
  | anchorSlot a j => simpa [walls,kind,src,dst,forwardH] using (signFacts (bad T S a j)).2.2
  | testL a j v =>
    change (goMid (sourceBit S v) (bad T S a j) - forwardH T S g (input v)).natAbs=1
    rw [forward_input]
    exact (midFacts _ _).2.2.1
  | testR a j v => exact (midFacts _ _).2.2.2.1
  | feeL a j => exact (midFacts _ _).2.2.1
  | feeR a j =>
    change (forwardH T S g (flag a (Fin.last r))-goMid (bad T S a j) (missed a g r)).natAbs=1
    rw [forward_flag]
    exact (midFacts _ _).2.2.2.1
end SlotHost

namespace SlotHost
open Finset
open scoped Classical
variable {n r B : ℕ}

theorem active_bad (T : Slots n r B) (S : Finset (Port n)) (a : Addr r) (j : Fin (B+1))
    (v : Option (Port n)) (activeV : active (T a j) v=true) (on : sourceBit S v=true) :
    bad T S a j=true := by
  simp only [bad,decide_eq_true_eq]
  rintro ⟨w, hword, matching⟩
  cases v with
  | none => simp [active,hword] at activeV
  | some p =>
    have hp : p∈S := by simpa [sourceBit] using on
    simp [active,hword,matching p hp] at activeV

theorem testFree (T : Slots n r B) (S : Finset (Port n)) (g a : Addr r) (j : Fin (B+1))
    (v : Option (Port n)) :
    toll T (.testL a j v) (forwardH T S g (dst (.testL a j v)) - forwardH T S g (src (.testL a j v))) = 0 := by
  change (if active (T a j) v && decide (goMid (sourceBit S v) (bad T S a j) -
    forwardH T S g (input v) < 0) then B+1 else 0) = 0
  rw [forward_input]
  by_cases h : active (T a j) v=true
  · have no : ¬(goMid (sourceBit S v) (bad T S a j) - signBit (sourceBit S v) < 0) := by
      intro w
      obtain ⟨on, good⟩ := (midFacts _ _).2.2.2.2.mp w
      simp [active_bad T S a j v h on] at good
    simp [no]
  · simp [Bool.eq_false_iff.mpr h]

theorem feeActual (T : Slots n r B) (S : Finset (Port n)) (g a : Addr r) (j : Fin (B+1)) :
    toll T (.feeL a j) (forwardH T S g (dst (.feeL a j)) - forwardH T S g (src (.feeL a j))) =
      if a=g then (if compatible (T a j) S then 0 else 1) else 0 := by
  change (if goMid (bad T S a j) (missed a g r) - signBit (bad T S a j) < 0 then 1 else 0) = _
  by_cases h : a=g
  · subst a
    by_cases b : compatible (T g j) S <;> simp [bad,b,goMid,signBit,missed_last]
  · by_cases b : compatible (T a j) S <;> simp [bad,h,b,goMid,signBit,missed_last]

theorem forward_valid (T : Slots n r B) (S : Finset (Port n)) (g : Addr r)
    (sum : (∑ j, if compatible (T g j) S then 0 else 1) ≤ B) : valid T S := by
  classical
  refine ⟨forwardH T S g, rfl, fun _ => rfl, forward_range T S g, forward_walls T S g, ?_⟩
  let pay (e : Edge n r B) := toll T e (forwardH T S g (dst e)-forwardH T S g (src e))
  let fee (j : Fin (B+1)) : Edge n r B := .feeL g j
  have inj : Function.Injective fee := by intro j k he; exact (Edge.feeL.inj he).2
  have off (e : Edge n r B) (he : e ∉ univ.image fee) : pay e=0 := by
    cases e with
    | testL a j v => exact testFree T S g a j v
    | feeL a j =>
      have ne : a≠g := fun eq => he (eq ▸ mem_image_of_mem fee (mem_univ j))
      simpa [pay,ne] using feeActual T S g a j
    | _ => rfl
  change (∑ e, pay e) ≤ B
  calc
    (∑ e, pay e) = ∑ e ∈ univ.image fee, pay e :=
      (sum_subset (subset_univ _) (fun e _ he => off e he)).symm
    _ = ∑ j, pay (fee j) := sum_image (fun j _ k _ eq => inj eq)
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simpa [fee,pay] using feeActual T S g g j
    _ ≤ _ := sum
end SlotHost

namespace SlotHost
open scoped Classical

private theorem ofValidOne {x : ℤ} (h : x.natAbs = 1) : x = -1 ∨ x = 1 := by
  have habs : |x| = 1 := by rw [Int.abs_eq_natAbs, h]; rfl
  rcases le_total x 0 with e | e
  · rw [abs_of_nonpos e] at habs
    omega
  · exact Or.inr ((abs_of_nonneg e).symm.trans habs)

private theorem ofValidBound {x : ℤ} (h : x.natAbs ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  apply abs_le.mp
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem ofValid {n r B : ℕ} (T : Slots n r B) (S : Finset (Port n)) (hv : valid T S) :
    ∃ a, (∑ j, if compatible (T a j) S then (0 : ℕ) else 1) ≤ B := by
  classical
  obtain ⟨h, hanc, hport, _, wall, budget⟩ := hv
  have lo : h .low = -1 := by
    have e := wall .anchorLow
    simp [walls, kind, src, dst, hanc] at e
    omega
  have hi : h .high = 1 := by simpa [walls, kind, src, dst, hanc] using wall .anchorHigh
  have pin (v : Port n) (hv : v ∈ S) : h (.pin v) = 1 := by
    have e := wall (.pinPort v)
    simp [walls, kind, src, dst, hport v, hv] at e
    omega
  let a : Addr r := fun t => if h (.rail t false) % 2 = 1 then false else true
  have railOdd (t : Fin r) : h (.rail t (a t)) % 2 = 1 := by
    have e := ofValidOne (x := h (.rail t true) - h (.rail t false))
      (by simpa [walls, kind, src, dst] using wall (.railFlip t))
    dsimp only [a]
    split <;> omega
  have hiddenOdd (t : Fin r) : h (.hidden a t) % 2 = 1 := by
    have l := ofValidOne (x := h (.tie a t)-h (.rail t (a t)))
      (by simpa [walls, kind, src, dst] using wall (.tieL a t))
    have u := ofValidOne (x := h (.hidden a t)-h (.tie a t))
      (by simpa [walls, kind, src, dst] using wall (.tieR a t))
    have o := railOdd t
    omega
  have flags (s : Fin (r+1)) : h (flag a s) = -1 := by
    induction s using Fin.induction with
    | zero => simpa [flag] using lo
    | succ t ih =>
      have enter := ofValidBound (x := h (.hidden a t)-h (flag a t.castSucc))
        (by simpa [walls, kind, src, dst] using wall (.enter a t))
      have exit := ofValidBound (x := h (.chain a t)-h (.hidden a t))
        (by simpa [walls, kind, src, dst] using wall (.exit a t))
      have chain := ofValidOne (x := h (.chain a t))
        (by simpa [walls, kind, src, dst, hanc] using wall (.anchorChain a t))
      have oddh := hiddenOdd t
      simpa only [flag, Fin.cases_succ] using (show h (.chain a t) = -1 by omega)
  let pay (e : Edge n r B) := toll T e (h (dst e)-h (src e))
  have singlePay (e : Edge n r B) : pay e ≤ B :=
    (Finset.single_le_sum (f := pay) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans budget
  have badInput (j : Fin (B+1)) (bad : ¬ compatible (T a j) S) :
      ∃ v : Option (Port n), active (T a j) v = true ∧ h (input v) = 1 := by
    cases wEq : T a j with
    | none => exact ⟨none, rfl, hi⟩
    | some w =>
      have nope : ¬∀ p∈S, w p.1 = p.2 := fun all => bad ⟨w, wEq, all⟩
      push Not at nope
      obtain ⟨p,hp,hne⟩ := nope
      exact ⟨some p, by simp [active, hne], pin p hp⟩
  have feeBound (j : Fin (B+1)) :
      (if compatible (T a j) S then (0 : ℕ) else 1) ≤ pay (.feeL a j) := by
    split
    next => exact Nat.zero_le _
    next bad =>
      obtain ⟨v,activeV,highV⟩ := badInput j bad
      have sl := ofValidOne (x := h (.slot a j))
        (by simpa [walls, kind, src, dst, hanc] using wall (.anchorSlot a j))
      have slotOne : h (.slot a j) = 1 := by
        rcases sl with neg | pos
        · have l := ofValidOne (x := h (.mid a j v)-h (input v))
            (by simpa [walls, kind, src, dst] using wall (.testL a j v))
          have u := ofValidOne (x := h (.slot a j)-h (.mid a j v))
            (by simpa [walls, kind, src, dst] using wall (.testR a j v))
          have down : h (.mid a j v) < h (input v) := by omega
          have charge := singlePay (.testL a j v)
          simp [pay, toll, src, dst, activeV, down] at charge
        · exact pos
      have l := ofValidOne (x := h (.fee a j)-h (.slot a j))
        (by simpa [walls, kind, src, dst] using wall (.feeL a j))
      have u := ofValidOne (x := h (flag a (Fin.last r))-h (.fee a j))
        (by simpa [walls, kind, src, dst] using wall (.feeR a j))
      have fl := flags (Fin.last r)
      have down : h (.fee a j) < h (.slot a j) := by omega
      simp [pay, toll, src, dst, down]
  refine ⟨a, le_trans ?_ budget⟩
  apply Finset.sum_le_sum_of_injOn (Edge.feeL a)
  · intro i _ j _ he
    exact Edge.feeL.inj he |>.2
  · exact Finset.subset_univ _
  · exact fun j _ => feeBound j
  · exact fun _ _ _ => Nat.zero_le _

end SlotHost

namespace SlotHost
open scoped Classical
theorem valid_iff {n r B : ℕ} (T : Slots n r B) (S : Finset (Port n)) :
    valid T S ↔ ∃ a, (∑ j, if compatible (T a j) S then (0 : ℕ) else 1) ≤ B :=
  ⟨ofValid T S, fun ⟨g,hs⟩ => forward_valid T S g hs⟩

theorem programValid {n r B : ℕ} (A : Finset (Fin n → Bool)) (ha : A.card ≤ 2^r*(B+1)) :
    ∃ T : Slots n r B, ∀ S, valid T S ↔ ∃ w∈A, ∀ v∈S,w v.1=v.2 := by
  obtain ⟨T,hs⟩ := PEqualNP.Outside.L_lib_2915.Slots.program A ha
  refine ⟨T,fun S => (valid_iff T S).trans ((Iff.trans ?_ (hs S).symm))⟩
  apply exists_congr
  intro a
  suffices he : (∑ j, if compatible (T a j) S then (0 : ℕ) else 1) =
      (∑ j, if ∃ w, T a j=some w ∧ ∀ v∈S,w v.1=v.2 then 0 else 1) by rw [he]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : compatible (T a j) S
  · simp only [h,ite_true]
    change (∃ w,T a j=some w ∧ ∀ v∈S,w v.1=v.2) at h
    exact (ite_eq_left h).symm
  · simp only [h,ite_false]
    change ¬(∃ w,T a j=some w ∧ ∀ v∈S,w v.1=v.2) at h
    exact (ite_eq_right h).symm
end SlotHost

end PEqualNP.Outside.L_lib_2915

open PEqualNP.Outside.L_lib_2915

theorem PEqualNP.Outside.L_lib_2915 : (∀ n r B : Nat, let V := Fin n × Bool
  let W := Fin n → Bool
  let target := fun (A : Finset W) (S : Finset V) =>
    ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2
  let models := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4)
      (toll : Fin q → Int → Nat) (S : Finset V) =>
    ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
      h s = 0 ∧ (∀ v, h (port v) = (if v ∈ S then 2 else 0)) ∧
      (∀ i, f i 0 = 0 ∧ f i 12 = 0 ∧ (∀ t < 12, f i t ≠ f i (t+1)) ∧
        (∑ t ∈ Finset.range 12, if ((f i t).val+1) % 3 = (f i (t+1)).val
          then (1 : Int) else -1) = 6*h i) ∧
      (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧
        let d := h (b e)-h (a e)
        if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
        else if kind e = 2 then d = 1 else d = 0) ∧
      (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ B
  let host := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4) =>
    Function.Injective port ∧ (∀ i, port i ≠ s) ∧
    ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
      let link := fun u v : Fin N => ∃ e, kind e ≠ 0 ∧
        ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
      ∀ u v, Relation.ReflTransGen link u v ↔ group u = group v
  let limit := 64*(n+1)*(r+B+2)*(2^r+1)
  (∃ N q : Nat, N ≤ limit ∧ q ≤ limit ∧ ∃ s port a b kind,
    host N q s port a b kind ∧ ∀ A : Finset W, A.card ≤ 2^r*(B+1) →
      ∃ toll, ∀ S, models N q s port a b kind toll S ↔ target A S) ∧
  ∀ N q s port a b kind, host N q s port a b kind → ∀ toll (A : Finset W),
    (∀ S, models N q s port a b kind toll S ↔ target A S) → A.card ≤ 2^r*(B+1)) := by
  classical
  intro n r B V W target models host limit
  constructor
  · let X := SlotHost.Node n r B
    let E := SlotHost.Edge n r B
    let p := Fintype.equivFin X
    let q := Fintype.equivFin E
    let a : E → X := SlotHost.src
    let b : E → X := SlotHost.dst
    let k : E → Fin 4 := SlotHost.kind
    let pt : V → X := SlotHost.Node.port
    let s : X := SlotHost.Node.anchor
    refine ⟨Fintype.card X, Fintype.card E, SlotHost.nodeCard n r B, SlotHost.edgeCard n r B,
      p s, fun v => p (pt v), fun e => p (a (q.symm e)), fun e => p (b (q.symm e)),
      fun e => k (q.symm e), ?_, ?_⟩
    · refine ⟨fun i j h => SlotHost.Node.port.inj (p.injective h), fun i h => ?_,
        fun v => SlotHost.grp (p.symm v), by simp [s, SlotHost.grp],
        fun v => by simp [pt, SlotHost.grp], fun u v => ?_⟩
      · have bad : SlotHost.Node.port i = (SlotHost.Node.anchor : X) := p.injective h
        cases bad
      · exact (Winding2915.relabelPaths p q a b k u v).trans (SlotHost.pathGroup _ _)
    · intro A hA
      obtain ⟨T, hT⟩ := SlotHost.programValid (n := n) (r := r) (B := B) A hA
      let fee := SlotHost.toll T
      refine ⟨fun e => fee (q.symm e), fun S => ?_⟩
      exact (Winding2915.physicalIff B (p s) (fun v => p (pt v)) (fun e => p (a (q.symm e)))
        (fun e => p (b (q.symm e))) (fun e => k (q.symm e)) (fun e => fee (q.symm e)) S).trans
        ((Winding2915.relabelFeasible p q B s pt a b k fee S).trans
          (hT S))
  · intro N q s port a b kind H toll A rep
    exact Upper.bound n r B N q s port a b kind H toll A rep
