import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61018

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

end PackedRect

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hj
      · exact hp
    let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
    have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
    have hbank := hRaw u v
    have hfg := hGoal u v
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [hjEq] at hbank hfg
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega


def lcGoal (n : Nat) : Nat := (1 <<< n) - 1

def lcMask (n : Nat) : Nat := (1 <<< (2*n)) - 1

def lcSep (n t a : Nat) : Nat :=
  if t = 0 then a &&& ((a >>> n) ^^^ lcGoal n) &&& lcGoal n
  else (a ^^^ (a >>> n)) &&& lcGoal n

def lcCov (n t : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => lcSep n t a ||| lcCov n t as

def lcFresh (n : Nat) (ws : List Nat) (z : Nat) : Bool :=
  z != 0 && z != lcMask n && !ws.contains z

def lcUnary (n : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  let z := a ^^^ lcMask n
  lcFresh n ws z && (check (z :: ws.erase a) || check (z :: ws))

def lcBin (n : Nat) (ws : List Nat) (a b z : Nat) (check : List Nat → Bool) : Bool :=
  lcFresh n ws z &&
    (let rs := (ws.erase a).erase b
     check (z :: rs) || check (z :: a :: rs) || check (z :: b :: rs) || check (z :: ws))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcGoal_bit (n i : Nat) : (lcGoal n).testBit i = decide (i < n) := by
  simp [lcGoal, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcMask_bit (n i : Nat) : (lcMask n).testBit i = decide (i < 2 * n) := by
  simp [lcMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_bit (n t i : Nat) (ws : List Nat) :
    (lcCov n t ws).testBit i = true ↔ ∃ a ∈ ws, (lcSep n t a).testBit i = true := by
  induction ws with
  | nil => simp [lcCov]
  | cons a as ih =>
    simp [lcCov, Nat.testBit_or, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_live {n k t : Nat} {ws : List Nat}
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) :
    lcCov n t ws = lcGoal n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lcGoal_bit]
  by_cases hi : i < n
  · simp only [hi, decide_true]
    apply (lcCov_bit n t i ws).mpr
    have pos : (lcGoal n).testBit i = true := by simp [lcGoal_bit, hi]
    have neg : (lcGoal n).testBit (n + i) = false := by
      simp only [lcGoal_bit, decide_eq_false_iff_not]
      omega
    by_cases ht : t = 0
    · subst t
      obtain ⟨w, hw, pa, na⟩ := liveDirected live pos neg
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      simp [lcSep, lcGoal_bit, hi, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, pa, na]
    · have ma : AgreesAt i (n + i) (lcMask n) := by
        simp only [AgreesAt, lcMask_bit]
        have i1 : i < 2*n := by omega
        have i2 : n+i < 2*n := by omega
        simp [i1, i2]
      have sep : ∃ w ∈ ws.toFinset, ¬ AgreesAt i (n+i) w := by
        by_contra! none
        have ba := liveAgrees live ma none
        exact Bool.noConfusion (pos.symm.trans (ba.trans neg))
      obtain ⟨w, hw, diff⟩ := sep
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      unfold AgreesAt at diff
      simp only [lcSep, ht, ite_false, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        lcGoal_bit, hi, decide_true, Bool.and_true]
      cases h : w.testBit i <;> cases g : w.testBit (n+i) <;> simp_all
  · simp only [hi, decide_false]
    cases hb : (lcCov n t ws).testBit i with
    | false => rfl
    | true =>
      obtain ⟨a, _, ha⟩ := (lcCov_bit n t i ws).mp hb
      by_cases ht : t = 0 <;> simp [lcSep, ht, Nat.testBit_and, lcGoal_bit, hi] at ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFresh_of {n z : Nat} {ws : List Nat} (p : properWord (lcMask n) z) (h : z ∉ ws) :
    lcFresh n ws z = true := by
  simp [lcFresh, p.1, p.2, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnary_pos {n : Nat} {ws : List Nat} {a : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (eq : ws.toFinset = insert a U)
    (fresh : lcFresh n ws (a ^^^ lcMask n) = true)
    (hz : a ^^^ lcMask n ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (a ^^^ lcMask n) U → check v = true) :
    lcUnary n ws a check = true := by
  let r := keepWord (decide (a ∈ U)) a ws
  have rs : r.toFinset = U := keepSet nd eq
  have nz : a ^^^ lcMask n ∉ r := fun h => hz (keepSubset _ _ _ _ h)
  have ok := cont ((a ^^^ lcMask n) :: r) (List.nodup_cons.mpr ⟨nz, keepNodup nd _ _⟩)
    (by simp [rs])
  by_cases h : a ∈ U <;> simp [lcUnary, fresh, r, keepWord, h] at ok ⊢ <;> simp [ok]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBin_pos {n : Nat} {ws : List Nat} {a b z : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (_ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (fresh : lcFresh n ws z = true) (hz : z ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert z U → check v = true) :
    lcBin n ws a b z check = true := by
  let r := (ws.erase a).erase b
  have rn : r.Nodup := (nd.erase a).erase b
  have ar : a ∉ r := fun h => (List.Nodup.not_mem_erase nd) (List.mem_of_mem_erase h)
  have br : b ∉ r := List.Nodup.not_mem_erase (nd.erase a)
  have zr : z ∉ r := fun h => hz (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have za : z ≠ a := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have zb : z ≠ b := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have rs : r.toFinset = (U.erase a).erase b := by
    dsimp [r]
    rw [eraseWordSet (nd.erase a), eraseWordSet nd, eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    tauto
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have ok := cont (z :: ws) (List.nodup_cons.mpr ⟨hz, nd⟩) (by simp [eq, ha, hb])
    simp [lcBin, fresh, ok]
  · have ok := cont (z :: a :: r) (by simp [List.nodup_cons, za, zr, ar, rn]) (by
      simp only [List.toFinset_cons, rs]
      rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)), Finset.insert_erase ha])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: b :: r) (by simp [List.nodup_cons, zb, zr, br, rn]) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.insert_erase hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: r) (List.nodup_cons.mpr ⟨zr,rn⟩) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinary_moves {n : Nat} {ws : List Nat} {a b : Nat} {U : Finset Nat} {d : Bool}
    {check : List Nat → Bool} (nd : ws.Nodup) (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (p : properWord (lcMask n) (binWord d a b)) (newWord : binWord d a b ∉ ws.toFinset)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (binWord d a b) U → check v = true) :
    (ws.any fun x => ws.any fun y => decide (x < y) &&
      (lcBin n ws x y (x &&& y) check || lcBin n ws x y (x ||| y) check)) = true := by
  have one : ∀ (x y : Nat), x < y → ws.toFinset = insert x (insert y U) →
      binWord d x y = binWord d a b →
      (ws.any fun a => ws.any fun b => decide (a < b) &&
        (lcBin n ws a b (a &&& b) check || lcBin n ws a b (a ||| b) check)) = true := by
    intro x y hxy he hz
    have xm : x ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    have ym : y ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    apply List.any_eq_true.mpr
    refine ⟨x, xm, List.any_eq_true.mpr ⟨y, ym, ?_⟩⟩
    have fresh : binWord d x y ∉ ws := fun h => newWord (hz ▸ List.mem_toFinset.mpr h)
    have pf : properWord (lcMask n) (binWord d x y) := hz ▸ p
    have ok := lcBin_pos (check := check) nd (Nat.ne_of_lt hxy) he (lcFresh_of pf fresh)
      fresh (by simpa [hz] using cont)
    cases d <;> simp_all [binWord]
  rcases lt_or_gt_of_ne ab with lt | gt
  · exact one a b lt eq rfl
  · exact one b a gt (eq.trans (by rw [Finset.insert_comm])) (binWord_comm d b a)

def lcForce {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun q _ => cont (q+1)) word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcForceEq {α : Type} (word : Nat) (cont : Nat → α) :
    lcForce word cont = cont word := by cases word <;> rfl

def lcFastUn (n t spare : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  lcForce (a ^^^ lcMask n) fun z =>
    lcFresh n ws z &&
      (z == lcGoal n ||
       (let rs := ws.erase a
        let full := lcGoal n
        let t' := t-1
        lcForce (lcCov n t' rs ||| lcSep n t' z) fun cover =>
          ((cover == full) && check (z :: rs)) ||
          ((decide (1 ≤ spare)) && ((cover ||| lcSep n t' a) == full) && check (z :: ws))))

def lcFastBin (n t spare : Nat) (ws rs : List Nat) (base a b z : Nat)
    (check : List Nat → Bool) : Bool :=
  lcForce z fun z =>
    lcFresh n ws z &&
     (z == lcGoal n ||
      lcForce (base ||| lcSep n t z) fun cover =>
       let full := lcGoal n
       ((cover == full) && check (z :: rs)) ||
       ((decide (1 ≤ spare)) &&
        ((((cover ||| lcSep n t a) == full) && check (z :: a :: rs)) ||
         (((cover ||| lcSep n t b) == full) && check (z :: b :: rs)))) ||
       ((decide (2 ≤ spare)) && check (z :: ws)))

def lcNegSep (n a : Nat) : Nat :=
  (a >>> n) &&& (lcGoal n ^^^ a) &&& lcGoal n

def lcUnate (n : Nat) (ws : List Nat) : Bool :=
  ws.all fun a =>
    let needed := lcCov n 1 (ws.erase a) ^^^ lcGoal n
    ((needed &&& lcSep n 0 a) == 0) || ((needed &&& lcNegSep n a) == 0)

def lcPolCover (mask goal : Nat) (S : Finset Nat) : Prop :=
  ∃ pol : Nat → Bool, ∀ i j : Nat, mask.testBit i = true → mask.testBit j = true →
    goal.testBit i = true → goal.testBit j = false →
    ∃ w ∈ S, w.testBit i = pol w ∧ w.testBit j = !(pol w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinOrient (d sign : Bool) (a b i j : Nat)
    (hi : (binWord d a b).testBit i = sign) (hj : (binWord d a b).testBit j = !sign) :
    (a.testBit i = sign ∧ a.testBit j = !sign) ∨
    (b.testBit i = sign ∧ b.testBit j = !sign) := by
  cases d <;> cases sign <;> cases ai : a.testBit i <;> cases aj : a.testBit j <;>
    cases bi : b.testBit i <;> cases bj : b.testBit j <;>
    simp_all [binWord, Nat.testBit_and, Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFlipOrient {mask a i : Nat} {s : Bool} (hm : mask.testBit i = true)
    (h : (mask ^^^ a).testBit i = s) : a.testBit i = !s := by
  cases s <;> cases ha : a.testBit i <;> simp_all [Nat.testBit_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateTight {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) : S.card + t = k + 1 → lcPolCover mask goal S := by
  induction live using LiveWord.ind with
  | stop hp =>
    intro _
    exact ⟨fun _ => true, fun i j _ _ h1 h2 => ⟨goal, by simp, h1, h2⟩⟩
  | @unary k t U a ha fresh tail ih =>
    intro tight
    have vu : mask ^^^ a ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      omega
    rw [Finset.card_insert_of_notMem au] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a then !(pol (mask ^^^ a)) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · exact ⟨a, Finset.mem_insert_self a U, by simpa using lcFlipOrient mi hi,
        by simpa using lcFlipOrient mj hj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem hu, by simpa [wa] using hi, by simpa [wa] using hj⟩
  | @binary k t U a b d ha hb hab fresh tail ih =>
    intro tight
    have vu : binWord d a b ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      have := Finset.card_insert_le b U
      omega
    have bu : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    have abu : a ∉ insert b U := by simp [hab, au]
    rw [Finset.card_insert_of_notMem abu, Finset.card_insert_of_notMem bu] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a ∨ w = b then pol (binWord d a b) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · rcases lcBinOrient d _ a b i j hi hj with ⟨ai, aj⟩ | ⟨bi, bj⟩
      · exact ⟨a, by simp, by simpa using ai, by simpa using aj⟩
      · exact ⟨b, by simp, by simpa using bi, by simpa using bj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      have wb : w ≠ b := fun h => bu (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [wa, wb] using hi, by simpa [wa, wb] using hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcTightOne {n : Nat} {ws : List Nat} {pol : Nat → Bool}
    (covers : ∀ i j : Nat, (lcMask n).testBit i = true → (lcMask n).testBit j = true →
      (lcGoal n).testBit i = true → (lcGoal n).testBit j = false →
      ∃ w ∈ ws.toFinset, w.testBit i = pol w ∧ w.testBit j = !(pol w))
    {a i : Nat} (hi : i < n) (other : (lcCov n 1 (ws.erase a)).testBit i = false) :
    a.testBit i = pol a ∧ a.testBit (n+i) = !(pol a) := by
  have pi : i < 2*n := by omega
  have pj : n+i < 2*n := by omega
  have gj : ¬ n+i < n := by omega
  obtain ⟨w, hw, wp, wn⟩ := covers i (n+i) (by simp [lcMask_bit, pi])
    (by simp [lcMask_bit, pj]) (by simp [lcGoal_bit, hi]) (by simp [lcGoal_bit, gj])
  by_cases wa : w = a
  · exact wa ▸ And.intro wp wn
  · have mem : w ∈ ws.erase a := (List.mem_erase_of_ne wa).mpr (List.mem_toFinset.mp hw)
    have sep : (lcSep n 1 w).testBit i = true := by
      cases hp : pol w <;>
        simp [lcSep, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, lcGoal_bit, hi, wp, wn, hp]
    have cv := (lcCov_bit n 1 i (ws.erase a)).mpr ⟨w, mem, sep⟩
    simp [other] at cv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateSound {n k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset)
    (tight : ws.length + t = k + 1) : lcUnate n ws = true := by
  obtain ⟨pol, covers⟩ := lcUnateTight live (by simpa [List.toFinset_card_of_nodup nd] using tight)
  unfold lcUnate
  apply List.all_eq_true.mpr
  intro a ha
  let cv := lcCov n 1 (ws.erase a)
  change ((cv ^^^ lcGoal n) &&& lcSep n 0 a == 0 || (cv ^^^ lcGoal n) &&& lcNegSep n a == 0) = true
  cases pa : pol a with
  | false =>
    have eq : (cv ^^^ lcGoal n) &&& lcSep n 0 a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcSep, Nat.testBit_and, ai, pa]
      · simp [lcSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]
  | true =>
    have eq : (cv ^^^ lcGoal n) &&& lcNegSep n a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcNegSep, Nat.testBit_and, Nat.testBit_shiftRight, aj, pa]
      · simp [lcNegSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]

def lcUSearch (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k + 1, t, ws =>
    ws.contains (lcGoal n) ||
      (decide (ws.length + t ≤ k + 2) && decide (t ≤ k + 1) &&
       (lcCov n t ws == lcGoal n) &&
       (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
       ((decide (0 < t) && ws.any (fun a => lcUnary n ws a (lcUSearch n k (t-1)))) ||
        ws.any (fun a => ws.any (fun b =>
          decide (a < b) &&
           (lcBin n ws a b (a &&& b) (lcUSearch n k t) ||
            lcBin n ws a b (a ||| b) (lcUSearch n k t))))))

def lcUFast (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k+1, t, ws =>
    ws.contains (lcGoal n) ||
    (decide (ws.length+t ≤ k+2) && decide (t ≤ k+1) && (lcCov n t ws == lcGoal n) &&
     (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
     (let spare := k+2-(ws.length+t)
      ((decide (0 < t) && ws.any (fun a => lcFastUn n t spare ws a (lcUFast n k (t-1)))) ||
       ws.any (fun a => ws.any (fun b =>
        decide (a<b) &&
          (let rs := (ws.erase a).erase b
           lcForce (lcCov n t rs) fun base =>
            lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
            lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchSound {n fuel k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) (cap : k ≤ fuel) :
    lcUSearch n fuel t ws = true := by
  induction fuel generalizing k t ws with
  | zero =>
    have eqk : k = 0 := by omega
    subst k
    obtain ⟨_, h, _⟩ := live
    have member : lcGoal n ∈ ws := List.mem_toFinset.mp (by rw [h]; simp)
    simp [lcUSearch, member]
  | succ fuel ih =>
    rw [lcUSearch]
    by_cases fin : lcGoal n ∈ ws
    · simp [fin]
    have size := liveWordSize live
    have card : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have len : ws.length + t ≤ fuel + 2 := by omega
    have nt : t ≤ fuel + 1 := by omega
    have cv := lcCov_live live
    have un : (decide (t = 0 ∨ ws.length+t ≠ fuel+2) || lcUnate n ws) = true := by
      by_cases tight : ws.length+t = fuel+2
      · have eqk : k = fuel+1 := by omega
        simp [lcUnateSound nd live (by omega)]
      · simp [tight]
    have absent : ws.contains (lcGoal n) = false := by simpa using fin
    simp only [absent, Bool.false_or, len, nt, decide_true,
      cv, beq_self_eq_true, un, Bool.true_and]
    cases k with
    | zero =>
      obtain ⟨_, h, _⟩ := live
      exact (fin (List.mem_toFinset.mp (by rw [h]; simp))).elim
    | succ k =>
      rcases live with ⟨u,U,a,rt,eq,_,fresh,tail⟩ | ⟨U,a,b,d,eq,_,_,ab,fresh,tail⟩
      · subst t
        have member : a ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
        have newWord : a ^^^ lcMask n ∉ ws := by
          intro h
          apply fresh
          rw [← eq, Nat.xor_comm]
          exact List.mem_toFinset.mpr h
        have proper : properWord (lcMask n) (a ^^^ lcMask n) := by
          rw [Nat.xor_comm]
          exact liveWordProper tail _ (Finset.mem_insert_self ..)
        have ok := lcUnary_pos (n := n) (ws := ws) (check := lcUSearch n fuel (u+1-1))
          nd eq (lcFresh_of proper newWord) newWord (by
            intro v vn ve
            apply ih vn (k := k) _ (by omega)
            simpa [ve, Nat.xor_comm a (lcMask n)] using tail)
        have ex : (ws.any fun a => lcUnary n ws a (lcUSearch n fuel (u+1-1))) = true :=
          List.any_eq_true.mpr ⟨a, member, ok⟩
        rw [ex]
        simp
      · have p := liveWordProper tail _ (Finset.mem_insert_self ..)
        have fm : binWord d a b ∉ ws.toFinset := eq ▸ fresh
        have ok := lcBinary_moves (check := lcUSearch n fuel t) nd ab eq p fm (by
          intro v vn ve
          apply ih vn (k := k) _ (by omega)
          simpa [ve] using tail)
        simp [ok]

private theorem lcUDemand {n k t : Nat} {ws : List Nat} (hs : lcUSearch n k t ws = true)
    (no : lcGoal n ∉ ws) : ws.length+t ≤ k+1 ∧ lcCov n t ws = lcGoal n := by
  cases k with
  | zero => simp [lcUSearch, no] at hs
  | succ k =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    rcases hs with goal | ⟨⟨⟨⟨size, ht⟩, cov⟩, _⟩, _⟩
    · contradiction
    · exact ⟨size, cov⟩

private theorem lcUCovErase {n t a : Nat} {ws : List Nat} (mem : a ∈ ws) :
    lcCov n t ws = lcSep n t a ||| lcCov n t (ws.erase a) := by
  induction ws with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp [lcCov]
    · have am : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [lcCov, List.erase_cons_tail, e, ih am, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]

private theorem lcUAbsentCons {x z : Nat} {ws : List Nat} (h : x ≠ z ∧ x ∉ ws) : x ∉ z :: ws := by
  simpa only [List.mem_cons, not_or] using h

private theorem lcUFastUnSound {n k t a : Nat} {ws : List Nat} (am : a ∈ ws)
    (no : lcGoal n ∉ ws) (ht : 0 < t)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcUnary n ws a (lcUSearch n k (t-1)) = true) :
    lcFastUn n t (k+2-(ws.length+t)) ws a (lcUFast n k (t-1)) = true := by
  let z := a ^^^ lcMask n
  change (lcFresh n ws z && (lcUSearch n k (t-1) (z :: ws.erase a) || lcUSearch n k (t-1) (z :: ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastUn, lcForceEq, ← show z = a ^^^ lcMask n from rfl, fresh, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ ws.erase a := fun h => no (List.mem_of_mem_erase h)
  rcases move with drop | keep
  · left
    obtain ⟨_, cov⟩ := lcUDemand drop (by apply lcUAbsentCons; exact ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · right
    obtain ⟨size,cov⟩ := lcUDemand keep (by apply lcUAbsentCons; exact ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    refine ⟨⟨by omega, ?_⟩, ih keep⟩
    rw [lcCov, lcUCovErase am] at cov
    simpa only [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov

private theorem lcUFastBinSound {n k t a b z : Nat} {ws : List Nat} (am : a ∈ ws) (bm : b ∈ ws)
    (ab : a < b) (no : lcGoal n ∉ ws)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcBin n ws a b z (lcUSearch n k t) = true) :
    lcFastBin n t (k+2-(ws.length+t)) ws ((ws.erase a).erase b)
      (lcCov n t ((ws.erase a).erase b)) a b z (lcUFast n k t) = true := by
  let rs := (ws.erase a).erase b
  change (lcFresh n ws z && (lcUSearch n k t (z::rs) || lcUSearch n k t (z::a::rs) ||
    lcUSearch n k t (z::b::rs) || lcUSearch n k t (z::ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastBin, lcForceEq, fresh, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ rs := fun h => no (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have br := (List.mem_erase_of_ne (Nat.ne_of_gt ab)).mpr bm
  have al := List.length_erase_of_mem am
  have bl : rs.length = (ws.erase a).length-1 := List.length_erase_of_mem br
  rcases move with ((drop | keepA) | keepB) | both
  · left; left
    obtain ⟨_, cov⟩ := lcUDemand drop (lcUAbsentCons ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · left; right
    have noA : lcGoal n ≠ a := fun e => no (e ▸ am)
    obtain ⟨size,cov⟩ := lcUDemand keepA (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noA,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inl ⟨?_, ih keepA⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · left; right
    have noB : lcGoal n ≠ b := fun e => no (e ▸ bm)
    obtain ⟨size,cov⟩ := lcUDemand keepB (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noB,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inr ⟨?_, ih keepB⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · right
    obtain ⟨size,_⟩ := lcUDemand both (lcUAbsentCons ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    exact ⟨by omega, ih both⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchToUFast {n k t : Nat} {ws : List Nat} (h : lcUSearch n k t ws = true) :
    lcUFast n k t ws = true := by
  induction k generalizing t ws with
  | zero => exact h
  | succ k ih =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    simp only [lcUFast, lcForceEq, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hit : lcGoal n ∈ ws
    · exact Or.inl hit
    obtain ⟨pre, (⟨ht,a,am,un⟩ | ⟨a,am,b,bm,ab,bin⟩)⟩ := h.resolve_left hit
    · exact Or.inr ⟨pre, Or.inl ⟨ht,a,am,lcUFastUnSound am hit ht ih un⟩⟩
    · refine Or.inr ⟨pre, Or.inr ⟨a,am,b,bm,ab,?_⟩⟩
      exact bin.imp (lcUFastBinSound am bm ab hit ih) (lcUFastBinSound am bm ab hit ih)

def lcUAtom (n k t : Nat) (ws : List Nat) (a : Nat) : Bool :=
  let spare := k+2-(ws.length+t)
  (decide (0 < t) && lcFastUn n t spare ws a (lcUFast n k (t-1))) ||
  ws.any (fun b => decide (a<b) &&
    (let rs := (ws.erase a).erase b
     lcForce (lcCov n t rs) fun base =>
       lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
       lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUFront {n k t : Nat} {ws : List Nat}
    (absent : ws.contains (lcGoal n) = false)
    (atoms : ∀ a ∈ ws, lcUAtom n k t ws a = false) :
    lcUFast n (k+1) t ws = false := by
  apply Bool.eq_false_iff.mpr
  intro hx
  rw [lcUFast] at hx
  simp only [absent, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hx
  rcases hx.2 with branch | branch
  · obtain ⟨ht, ha⟩ := branch
    obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp ha
    have bad := atoms a mem
    simp [lcUAtom, ht, pos] at bad
  · obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp branch
    have bad := atoms a mem
    simp [lcUAtom, pos] at bad

def lcPin0 : Nat := ((((((((((0x3 <<< 60) ||| 0x3003003003003) <<< 60) ||| 0x3003003003003) <<< 60) ||| 0x3003000000000) <<< 60) ||| 0x0) <<< 60) ||| 0xfffffffff)
def lcPin1 : Nat := ((((((((((0x1c <<< 60) ||| 0x1c01c01c01c01c) <<< 60) ||| 0x1c01c01c01c01c) <<< 60) ||| 0x1c01c000000000) <<< 60) ||| 0x0) <<< 60) ||| 0xffffff000000000)
def lcPin2 : Nat := ((((((((((0xe0 <<< 60) ||| 0xe00e00e00e00e0) <<< 60) ||| 0xe00e00e00e00e0) <<< 60) ||| 0xe00e0000000000) <<< 60) ||| 0xffffff) <<< 60) ||| 0x0)
def lcPin3 : Nat := ((((((((((0x300 <<< 60) ||| 0x300300300300300) <<< 60) ||| 0x300300300300300) <<< 60) ||| 0x300300000000000) <<< 60) ||| 0xfffffffff000000) <<< 60) ||| 0x0)
def lcPin4 : Nat := ((((((((((0xc00 <<< 60) ||| 0xc00c00c00c00c00) <<< 60) ||| 0xc00c00c00c00c00) <<< 60) ||| 0xc00c00fffffffff) <<< 60) ||| 0x0) <<< 60) ||| 0x0)
def lcPin5 : Nat := ((((((((((0x1 <<< 60) ||| 0x1001001001001) <<< 60) ||| 0x1001001001001) <<< 60) ||| 0x1001000000fff) <<< 60) ||| 0xfff000fff) <<< 60) ||| 0xfff000000000)
def lcPin6 : Nat := ((((((((((0x24 <<< 60) ||| 0x24024024024024) <<< 60) ||| 0x24024024024024) <<< 60) ||| 0x24024000fff000) <<< 60) ||| 0xfff000000000) <<< 60) ||| 0xfff)
def lcPin7 : Nat := ((((((((((0x48 <<< 60) ||| 0x48048048048048) <<< 60) ||| 0x48048048048048) <<< 60) ||| 0x48048fff000000) <<< 60) ||| 0xfff000000000000) <<< 60) ||| 0xfff000)
def lcPin8 : Nat := ((((((((((0x502 <<< 60) ||| 0x502502502502502) <<< 60) ||| 0x502502502502502) <<< 60) ||| 0x502502000000000) <<< 60) ||| 0xfff000) <<< 60) ||| 0xfff000000000000)
def lcPin9 : Nat := ((((((((((0xa90 <<< 60) ||| 0xa90a90a90a90a90) <<< 60) ||| 0xa90a90a90a90a90) <<< 60) ||| 0xa90a90000000000) <<< 60) ||| 0x0) <<< 60) ||| 0xfff000000)

def lcPins : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

def lcStock487 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock495 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock503 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock505 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock507 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock509 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock510 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock511 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock743 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock751 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock759 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock761 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock763 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock765 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock766 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock767 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock807 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin8, lcPin9]
def lcStock815 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin8, lcPin9]
def lcStock823 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock825 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock827 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock829 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock830 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock831 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]
def lcStock871 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock879 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock887 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock889 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock891 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock893 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock894 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock895 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock935 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock943 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock951 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock953 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock955 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock957 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock958 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock959 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock967 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock975 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock983 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock985 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock987 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock989 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock990 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock991 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock999 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1007 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1015 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1017 : List Nat := [lcPin0, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1019 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1021 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1022 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1023 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

def lcHardCases : List (List Nat × Nat) := [
  (lcStock487, 1), (lcStock487, 2), (lcStock487, 3),
  (lcStock495, 1), (lcStock495, 2),
  (lcStock503, 1), (lcStock503, 2),
  (lcStock505, 1), (lcStock505, 2), (lcStock505, 3),
  (lcStock507, 1), (lcStock507, 2),
  (lcStock509, 1), (lcStock509, 2),
  (lcStock510, 1), (lcStock510, 2),
  (lcStock511, 1),
  (lcStock743, 1), (lcStock743, 2), (lcStock743, 3),
  (lcStock751, 1), (lcStock751, 2),
  (lcStock759, 1), (lcStock759, 2),
  (lcStock761, 1), (lcStock761, 2), (lcStock761, 3),
  (lcStock763, 1), (lcStock763, 2),
  (lcStock765, 1), (lcStock765, 2),
  (lcStock766, 1), (lcStock766, 2),
  (lcStock767, 1),
  (lcStock807, 1), (lcStock807, 2), (lcStock807, 3), (lcStock807, 4),
  (lcStock815, 1), (lcStock815, 2), (lcStock815, 3),
  (lcStock823, 1), (lcStock823, 2), (lcStock823, 3),
  (lcStock825, 1), (lcStock825, 2), (lcStock825, 3), (lcStock825, 4),
  (lcStock827, 1), (lcStock827, 2), (lcStock827, 3),
  (lcStock829, 1), (lcStock829, 2), (lcStock829, 3),
  (lcStock830, 1), (lcStock830, 2), (lcStock830, 3),
  (lcStock831, 1), (lcStock831, 2),
  (lcStock871, 1), (lcStock871, 2), (lcStock871, 3),
  (lcStock879, 1), (lcStock879, 2),
  (lcStock887, 1), (lcStock887, 2),
  (lcStock889, 1), (lcStock889, 2), (lcStock889, 3),
  (lcStock891, 1), (lcStock891, 2),
  (lcStock893, 1), (lcStock893, 2),
  (lcStock894, 1), (lcStock894, 2),
  (lcStock895, 1),
  (lcStock935, 1), (lcStock935, 2), (lcStock935, 3),
  (lcStock943, 1), (lcStock943, 2),
  (lcStock951, 1), (lcStock951, 2),
  (lcStock953, 1), (lcStock953, 2), (lcStock953, 3),
  (lcStock955, 1), (lcStock955, 2),
  (lcStock957, 1), (lcStock957, 2),
  (lcStock958, 1), (lcStock958, 2),
  (lcStock959, 1),
  (lcStock967, 1), (lcStock967, 2), (lcStock967, 3),
  (lcStock975, 1), (lcStock975, 2),
  (lcStock983, 1), (lcStock983, 2),
  (lcStock985, 1), (lcStock985, 2), (lcStock985, 3),
  (lcStock987, 1), (lcStock987, 2),
  (lcStock989, 1), (lcStock989, 2),
  (lcStock990, 1), (lcStock990, 2),
  (lcStock991, 1),
  (lcStock999, 1), (lcStock999, 2),
  (lcStock1007, 1),
  (lcStock1015, 1),
  (lcStock1017, 1), (lcStock1017, 2),
  (lcStock1019, 1),
  (lcStock1021, 1),
  (lcStock1022, 1),
  (lcStock1023, 0)]

def lcCandidate (ws : List Nat) (t : Nat) : Bool :=
  decide (ws.length + t ≤ 10) && (lcCov 156 t ws == lcGoal 156)

def lcClassified (ws : List Nat) : Bool :=
  !ws.contains (lcGoal 156) && (List.range 10).all (fun t =>
    !lcCandidate ws t || lcHardCases.contains (ws,t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsClassified : lcPins.sublists.all lcClassified = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsComb
    (h : ∀ i ∈ lcHardCases, lcUFast 156 9 i.2 i.1 = false) :
    ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, lcUFast 156 9 t ws = false := by
  intro ws hw t ht
  have x := List.all_eq_true.mp lcRootsClassified ws hw
  change (!ws.contains (lcGoal 156) && (List.range 10).all _) = true at x
  obtain ⟨noGoal, xc⟩ := Bool.and_eq_true_iff.mp x
  have y := List.all_eq_true.mp xc t ht
  by_cases can : lcCandidate ws t = true
  · have yes : (ws,t) ∈ lcHardCases := by
      simpa only [can, Bool.not_true, Bool.false_or, List.contains_iff_mem] using y
    exact h (ws,t) yes
  · have g : ws.contains (lcGoal 156) = false := by simpa using noGoal
    have cc : lcCandidate ws t = false := Bool.eq_false_iff.mpr can
    unfold lcCandidate at cc
    rw [lcUFast]
    simp only [g, Bool.false_or]
    cases hsize : decide (ws.length+t ≤ 10) <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packedLowerOf
    (sound : ∀ {k t : Nat} {ws : List Nat}, ws.Nodup →
      LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset → k ≤ 9 →
      lcUFast 156 9 t ws = true)
    (excluded : ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, lcUFast 156 9 t ws = false) :
    Lower (lcMask 156) lcPins (lcGoal 156) 10 := by
  intro values built hit
  by_contra! short
  have masked : ∀ w ∈ lcPins, Masked (lcMask 156) w :=
    stockMaskedOfCheck (by decide +kernel)
  have proper : properWord (lcMask 156) (lcGoal 156) := by unfold properWord; decide +kernel
  obtain ⟨k,t,S,depth,live,pins⟩ := extractWordLive masked built hit proper
  let ws := lcPins.filter (fun w => decide (w ∈ S))
  have sub : ws.Sublist lcPins := List.filter_sublist
  have nd : ws.Nodup := sub.nodup (by decide +kernel : lcPins.Nodup)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hw => ⟨pins w hw, hw⟩⟩
  have size := (liveWordSize live).1
  have possible := sound nd (eq.symm ▸ live) (by omega)
  have impossible := excluded ws (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega))
  simp_all

def pairIndex (j : Fin 312) : Fin 312 :=
  Fin.ofNat 312 (if j.val < 156 then ([1, 2, 4, 5, 8, 10, 13, 15, 16, 17, 20, 21, 22] : List Nat).getD (j.val / 12) 0
      else ([0, 3, 6, 7, 9, 11, 12, 14, 18, 19, 23, 24] : List Nat).getD ((j.val-156) % 12) 0)

def rawPromise : List (BitVec 25) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerOnPairs (h : Lower (lcMask 156) lcPins (lcGoal 156) 10) :
    Lower (fullMask 25) (rawPromise.map BitVec.toNat) (7578934 : BitVec 25).toNat 10 := by
  apply lowerRelabelMasked pairIndex h
  · decide +kernel
  · decide +kernel
  · apply suppliesOfCheck
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem promiseFromPairs (h : Lower (lcMask 156) lcPins (lcGoal 156) 10) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 9 ∧ PEqualNP.Represents.Represents
        (fun u v : Fin 5 => (7578934 : ℕ).testBit (5 * u.val + v.val)) C := by
  apply promiseLower (n := 5) (m := 5) rawPromise (7578934 : BitVec 25) _ _ _ (lowerOnPairs h) (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromRootCases (closed : ∀ i ∈ lcHardCases, lcUFast 156 9 i.2 i.1 = false) : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7578934 : ℕ).testBit (5 * u.val + v.val)) C)) := by
  apply promiseFromPairs
  apply packedLowerOf
  · intro k t ws nd live cap
    exact lcUSearchToUFast (lcUSearchSound nd live cap)
  · exact lcRootsComb closed

def lcUUnaryAt (n k t : Nat) (ws : List Nat) (a : Nat) : Bool :=
  decide (0 < t) && lcFastUn n t (k+2-(ws.length+t)) ws a (lcUFast n k (t-1))

def lcUBinaryAt (n k t : Nat) (ws : List Nat) (a b : Nat) : Bool :=
  decide (a < b) &&
    (let rs := (ws.erase a).erase b
     let spare := k+2-(ws.length+t)
     lcForce (lcCov n t rs) fun base =>
       lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
       lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUAtomSplit {n k t : Nat} {ws : List Nat} {a : Nat}
    (un : lcUUnaryAt n k t ws a = false)
    (bi : ∀ b ∈ ws, lcUBinaryAt n k t ws a b = false) :
    lcUAtom n k t ws a = false := by
  change (lcUUnaryAt n k t ws a || ws.any (lcUBinaryAt n k t ws a)) = false
  simpa [un] using List.any_eq_false.mpr (fun x hx => by simp [bi x hx])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn487n1p0 : lcUUnaryAt 156 8 1 lcStock487 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q1 : lcUBinaryAt 156 8 1 lcStock487 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q2 : lcUBinaryAt 156 8 1 lcStock487 lcPin0 lcPin2 = false := by decide +kernel

def lcBi487n1p0q6c1h0s : List Nat := [(lcPin0 ||| lcPin6), lcPin1, lcPin2, lcPin5, lcPin7, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a0 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a1 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a2 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a3 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a4 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0a5 : lcUAtom 156 7 1 lcBi487n1p0q6c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6c1h0 : lcUFast 156 8 1 ((lcPin0 ||| lcPin6) :: ((lcStock487.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 156 8 1 lcBi487n1p0q6c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p0q6c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p0q6c1h0a0
  · exact lcBi487n1p0q6c1h0a1
  · exact lcBi487n1p0q6c1h0a2
  · exact lcBi487n1p0q6c1h0a3
  · exact lcBi487n1p0q6c1h0a4
  · exact lcBi487n1p0q6c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q6 : lcUBinaryAt 156 8 1 lcStock487 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi487n1p0q6c1h0]
  decide +kernel

def lcBi487n1p0q7c1h0s : List Nat := [(lcPin0 ||| lcPin7), lcPin1, lcPin2, lcPin5, lcPin6, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a0 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a1 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a2 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a3 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a4 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0a5 : lcUAtom 156 7 1 lcBi487n1p0q7c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7c1h0 : lcUFast 156 8 1 ((lcPin0 ||| lcPin7) :: ((lcStock487.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi487n1p0q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p0q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p0q7c1h0a0
  · exact lcBi487n1p0q7c1h0a1
  · exact lcBi487n1p0q7c1h0a2
  · exact lcBi487n1p0q7c1h0a3
  · exact lcBi487n1p0q7c1h0a4
  · exact lcBi487n1p0q7c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q7 : lcUBinaryAt 156 8 1 lcStock487 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi487n1p0q7c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p0q8 : lcUBinaryAt 156 8 1 lcStock487 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p0 : lcUAtom 156 8 1 lcStock487 lcPin0 = false := by
  apply lcUAtomSplit lcUn487n1p0
  intro b hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi487n1p0q1
  · exact lcBi487n1p0q2
  · decide +kernel
  · exact lcBi487n1p0q6
  · exact lcBi487n1p0q7
  · exact lcBi487n1p0q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn487n1p1 : lcUUnaryAt 156 8 1 lcStock487 lcPin1 = false := by decide +kernel

def lcBi487n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin6, lcPin7, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0a5 : lcUAtom 156 7 1 lcBi487n1p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock487.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi487n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p1q2c1h0a0
  · exact lcBi487n1p1q2c1h0a1
  · exact lcBi487n1p1q2c1h0a2
  · exact lcBi487n1p1q2c1h0a3
  · exact lcBi487n1p1q2c1h0a4
  · exact lcBi487n1p1q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q2 : lcUBinaryAt 156 8 1 lcStock487 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi487n1p1q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q6 : lcUBinaryAt 156 8 1 lcStock487 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p1q7 : lcUBinaryAt 156 8 1 lcStock487 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p1 : lcUAtom 156 8 1 lcStock487 lcPin1 = false := by
  apply lcUAtomSplit lcUn487n1p1
  intro b hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi487n1p1q2
  · decide +kernel
  · exact lcBi487n1p1q6
  · exact lcBi487n1p1q7
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p2 : lcUAtom 156 8 1 lcStock487 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn487n1p5 : lcUUnaryAt 156 8 1 lcStock487 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q1 : lcUBinaryAt 156 8 1 lcStock487 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q2 : lcUBinaryAt 156 8 1 lcStock487 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q6 : lcUBinaryAt 156 8 1 lcStock487 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q7 : lcUBinaryAt 156 8 1 lcStock487 lcPin5 lcPin7 = false := by decide +kernel

def lcBi487n1p5q8c1h1s : List Nat := [(lcPin5 ||| lcPin8), lcPin5, lcPin0, lcPin1, lcPin2, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a0 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a1 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a2 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a3 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a4 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a5 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1a6 : lcUAtom 156 7 1 lcBi487n1p5q8c1h1s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin5 :: ((lcStock487.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi487n1p5q8c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p5q8c1h1a0
  · exact lcBi487n1p5q8c1h1a1
  · exact lcBi487n1p5q8c1h1a2
  · exact lcBi487n1p5q8c1h1a3
  · exact lcBi487n1p5q8c1h1a4
  · exact lcBi487n1p5q8c1h1a5
  · exact lcBi487n1p5q8c1h1a6


def lcBi487n1p5q8c1h2s : List Nat := [(lcPin5 ||| lcPin8), lcPin8, lcPin0, lcPin1, lcPin2, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a0 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a1 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a2 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a3 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a4 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a5 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2a6 : lcUAtom 156 7 1 lcBi487n1p5q8c1h2s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin8 :: ((lcStock487.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi487n1p5q8c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p5q8c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p5q8c1h2a0
  · exact lcBi487n1p5q8c1h2a1
  · exact lcBi487n1p5q8c1h2a2
  · exact lcBi487n1p5q8c1h2a3
  · exact lcBi487n1p5q8c1h2a4
  · exact lcBi487n1p5q8c1h2a5
  · exact lcBi487n1p5q8c1h2a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p5q8 : lcUBinaryAt 156 8 1 lcStock487 lcPin5 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi487n1p5q8c1h1, lcBi487n1p5q8c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p5 : lcUAtom 156 8 1 lcStock487 lcPin5 = false := by
  apply lcUAtomSplit lcUn487n1p5
  intro b hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi487n1p5q1
  · exact lcBi487n1p5q2
  · decide +kernel
  · exact lcBi487n1p5q6
  · exact lcBi487n1p5q7
  · exact lcBi487n1p5q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn487n1p6 : lcUUnaryAt 156 8 1 lcStock487 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q2 : lcUBinaryAt 156 8 1 lcStock487 lcPin6 lcPin2 = false := by decide +kernel

def lcBi487n1p6q7c1h0s : List Nat := [(lcPin6 ||| lcPin7), lcPin0, lcPin1, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a0 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s (lcPin6 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a1 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a2 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a3 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a4 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0a5 : lcUAtom 156 7 1 lcBi487n1p6q7c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7c1h0 : lcUFast 156 8 1 ((lcPin6 ||| lcPin7) :: ((lcStock487.erase lcPin6).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi487n1p6q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi487n1p6q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi487n1p6q7c1h0a0
  · exact lcBi487n1p6q7c1h0a1
  · exact lcBi487n1p6q7c1h0a2
  · exact lcBi487n1p6q7c1h0a3
  · exact lcBi487n1p6q7c1h0a4
  · exact lcBi487n1p6q7c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q7 : lcUBinaryAt 156 8 1 lcStock487 lcPin6 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi487n1p6q7c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p6q8 : lcUBinaryAt 156 8 1 lcStock487 lcPin6 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p6 : lcUAtom 156 8 1 lcStock487 lcPin6 = false := by
  apply lcUAtomSplit lcUn487n1p6
  intro b hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi487n1p6q2
  · decide +kernel
  · decide +kernel
  · exact lcBi487n1p6q7
  · exact lcBi487n1p6q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn487n1p7 : lcUUnaryAt 156 8 1 lcStock487 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p7q2 : lcUBinaryAt 156 8 1 lcStock487 lcPin7 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi487n1p7q8 : lcUBinaryAt 156 8 1 lcStock487 lcPin7 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p7 : lcUAtom 156 8 1 lcStock487 lcPin7 = false := by
  apply lcUAtomSplit lcUn487n1p7
  intro b hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi487n1p7q2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi487n1p7q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n1p8 : lcUAtom 156 8 1 lcStock487 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed487n1 : lcUFast 156 9 1 lcStock487 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt487n1p0
  · exact lcAt487n1p1
  · exact lcAt487n1p2
  · exact lcAt487n1p5
  · exact lcAt487n1p6
  · exact lcAt487n1p7
  · exact lcAt487n1p8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p0 : lcUAtom 156 8 2 lcStock487 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p1 : lcUAtom 156 8 2 lcStock487 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p2 : lcUAtom 156 8 2 lcStock487 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p5 : lcUAtom 156 8 2 lcStock487 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p6 : lcUAtom 156 8 2 lcStock487 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p7 : lcUAtom 156 8 2 lcStock487 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt487n2p8 : lcUAtom 156 8 2 lcStock487 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed487n2 : lcUFast 156 9 2 lcStock487 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock487, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt487n2p0
  · exact lcAt487n2p1
  · exact lcAt487n2p2
  · exact lcAt487n2p5
  · exact lcAt487n2p6
  · exact lcAt487n2p7
  · exact lcAt487n2p8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed487n3 : lcUFast 156 9 3 lcStock487 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed495n1 : lcUFast 156 9 1 lcStock495 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed495n2 : lcUFast 156 9 2 lcStock495 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed503n1 : lcUFast 156 9 1 lcStock503 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed503n2 : lcUFast 156 9 2 lcStock503 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p0 : lcUAtom 156 8 1 lcStock505 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn505n1p3 : lcUUnaryAt 156 8 1 lcStock505 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p3q4 : lcUBinaryAt 156 8 1 lcStock505 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p3q8 : lcUBinaryAt 156 8 1 lcStock505 lcPin3 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p3 : lcUAtom 156 8 1 lcStock505 lcPin3 = false := by
  apply lcUAtomSplit lcUn505n1p3
  intro b hmem
  simp only [lcStock505, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi505n1p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi505n1p3q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p4 : lcUAtom 156 8 1 lcStock505 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn505n1p5 : lcUUnaryAt 156 8 1 lcStock505 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p5q3 : lcUBinaryAt 156 8 1 lcStock505 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p5q4 : lcUBinaryAt 156 8 1 lcStock505 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p5q6 : lcUBinaryAt 156 8 1 lcStock505 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p5q7 : lcUBinaryAt 156 8 1 lcStock505 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p5q8 : lcUBinaryAt 156 8 1 lcStock505 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p5 : lcUAtom 156 8 1 lcStock505 lcPin5 = false := by
  apply lcUAtomSplit lcUn505n1p5
  intro b hmem
  simp only [lcStock505, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi505n1p5q3
  · exact lcBi505n1p5q4
  · decide +kernel
  · exact lcBi505n1p5q6
  · exact lcBi505n1p5q7
  · exact lcBi505n1p5q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn505n1p6 : lcUUnaryAt 156 8 1 lcStock505 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p6q7 : lcUBinaryAt 156 8 1 lcStock505 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi505n1p6q8 : lcUBinaryAt 156 8 1 lcStock505 lcPin6 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p6 : lcUAtom 156 8 1 lcStock505 lcPin6 = false := by
  apply lcUAtomSplit lcUn505n1p6
  intro b hmem
  simp only [lcStock505, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi505n1p6q7
  · exact lcBi505n1p6q8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p7 : lcUAtom 156 8 1 lcStock505 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt505n1p8 : lcUAtom 156 8 1 lcStock505 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed505n1 : lcUFast 156 9 1 lcStock505 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock505, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt505n1p0
  · exact lcAt505n1p3
  · exact lcAt505n1p4
  · exact lcAt505n1p5
  · exact lcAt505n1p6
  · exact lcAt505n1p7
  · exact lcAt505n1p8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed505n2 : lcUFast 156 9 2 lcStock505 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed505n3 : lcUFast 156 9 3 lcStock505 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed507n1 : lcUFast 156 9 1 lcStock507 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed507n2 : lcUFast 156 9 2 lcStock507 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed509n1 : lcUFast 156 9 1 lcStock509 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed509n2 : lcUFast 156 9 2 lcStock509 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed510n1 : lcUFast 156 9 1 lcStock510 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed510n2 : lcUFast 156 9 2 lcStock510 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed511n1 : lcUFast 156 9 1 lcStock511 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p0 : lcUUnaryAt 156 8 1 lcStock743 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p0q1 : lcUBinaryAt 156 8 1 lcStock743 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p0q2 : lcUBinaryAt 156 8 1 lcStock743 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p0q6 : lcUBinaryAt 156 8 1 lcStock743 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p0q7 : lcUBinaryAt 156 8 1 lcStock743 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p0 : lcUAtom 156 8 1 lcStock743 lcPin0 = false := by
  apply lcUAtomSplit lcUn743n1p0
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi743n1p0q1
  · exact lcBi743n1p0q2
  · decide +kernel
  · exact lcBi743n1p0q6
  · exact lcBi743n1p0q7
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p1 : lcUUnaryAt 156 8 1 lcStock743 lcPin1 = false := by decide +kernel

def lcBi743n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0a5 : lcUAtom 156 7 1 lcBi743n1p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock743.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi743n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p1q2c1h0a0
  · exact lcBi743n1p1q2c1h0a1
  · exact lcBi743n1p1q2c1h0a2
  · exact lcBi743n1p1q2c1h0a3
  · exact lcBi743n1p1q2c1h0a4
  · exact lcBi743n1p1q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q2 : lcUBinaryAt 156 8 1 lcStock743 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p1q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p1q9 : lcUBinaryAt 156 8 1 lcStock743 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p1 : lcUAtom 156 8 1 lcStock743 lcPin1 = false := by
  apply lcUAtomSplit lcUn743n1p1
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi743n1p1q2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi743n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p2 : lcUUnaryAt 156 8 1 lcStock743 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p2q9 : lcUBinaryAt 156 8 1 lcStock743 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p2 : lcUAtom 156 8 1 lcStock743 lcPin2 = false := by
  apply lcUAtomSplit lcUn743n1p2
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi743n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p5 : lcUUnaryAt 156 8 1 lcStock743 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q0 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin0 = false := by decide +kernel

def lcBi743n1p5q1c1h0s : List Nat := [(lcPin5 ||| lcPin1), lcPin0, lcPin2, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a0 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s (lcPin5 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a1 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a2 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a3 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a4 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0a5 : lcUAtom 156 7 1 lcBi743n1p5q1c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1c1h0 : lcUFast 156 8 1 ((lcPin5 ||| lcPin1) :: ((lcStock743.erase lcPin5).erase lcPin1)) = false := by
  change lcUFast 156 8 1 lcBi743n1p5q1c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p5q1c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p5q1c1h0a0
  · exact lcBi743n1p5q1c1h0a1
  · exact lcBi743n1p5q1c1h0a2
  · exact lcBi743n1p5q1c1h0a3
  · exact lcBi743n1p5q1c1h0a4
  · exact lcBi743n1p5q1c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q1 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p5q1c1h0]
  decide +kernel

def lcBi743n1p5q2c1h0s : List Nat := [(lcPin5 ||| lcPin2), lcPin0, lcPin1, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a0 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s (lcPin5 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a1 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a2 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a3 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a4 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0a5 : lcUAtom 156 7 1 lcBi743n1p5q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2c1h0 : lcUFast 156 8 1 ((lcPin5 ||| lcPin2) :: ((lcStock743.erase lcPin5).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi743n1p5q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p5q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p5q2c1h0a0
  · exact lcBi743n1p5q2c1h0a1
  · exact lcBi743n1p5q2c1h0a2
  · exact lcBi743n1p5q2c1h0a3
  · exact lcBi743n1p5q2c1h0a4
  · exact lcBi743n1p5q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q2 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p5q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q6 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q7 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p5q9 : lcUBinaryAt 156 8 1 lcStock743 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p5 : lcUAtom 156 8 1 lcStock743 lcPin5 = false := by
  apply lcUAtomSplit lcUn743n1p5
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p5q0
  · exact lcBi743n1p5q1
  · exact lcBi743n1p5q2
  · decide +kernel
  · exact lcBi743n1p5q6
  · exact lcBi743n1p5q7
  · exact lcBi743n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p6 : lcUUnaryAt 156 8 1 lcStock743 lcPin6 = false := by decide +kernel

def lcBi743n1p6q7c1h0s : List Nat := [(lcPin6 ||| lcPin7), lcPin0, lcPin1, lcPin2, lcPin5, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a0 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s (lcPin6 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a1 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a2 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a3 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a4 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0a5 : lcUAtom 156 7 1 lcBi743n1p6q7c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7c1h0 : lcUFast 156 8 1 ((lcPin6 ||| lcPin7) :: ((lcStock743.erase lcPin6).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi743n1p6q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p6q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p6q7c1h0a0
  · exact lcBi743n1p6q7c1h0a1
  · exact lcBi743n1p6q7c1h0a2
  · exact lcBi743n1p6q7c1h0a3
  · exact lcBi743n1p6q7c1h0a4
  · exact lcBi743n1p6q7c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q7 : lcUBinaryAt 156 8 1 lcStock743 lcPin6 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p6q7c1h0]
  decide +kernel

def lcBi743n1p6q9c1h2s : List Nat := [(lcPin6 ||| lcPin9), lcPin9, lcPin0, lcPin1, lcPin2, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a0 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s (lcPin6 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a1 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a2 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a3 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a4 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a5 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2a6 : lcUAtom 156 7 1 lcBi743n1p6q9c1h2s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9c1h2 : lcUFast 156 8 1 ((lcPin6 ||| lcPin9) :: lcPin9 :: ((lcStock743.erase lcPin6).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi743n1p6q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p6q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p6q9c1h2a0
  · exact lcBi743n1p6q9c1h2a1
  · exact lcBi743n1p6q9c1h2a2
  · exact lcBi743n1p6q9c1h2a3
  · exact lcBi743n1p6q9c1h2a4
  · exact lcBi743n1p6q9c1h2a5
  · exact lcBi743n1p6q9c1h2a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p6q9 : lcUBinaryAt 156 8 1 lcStock743 lcPin6 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p6q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p6 : lcUAtom 156 8 1 lcStock743 lcPin6 = false := by
  apply lcUAtomSplit lcUn743n1p6
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi743n1p6q7
  · exact lcBi743n1p6q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn743n1p7 : lcUUnaryAt 156 8 1 lcStock743 lcPin7 = false := by decide +kernel

def lcBi743n1p7q9c1h2s : List Nat := [(lcPin7 ||| lcPin9), lcPin9, lcPin0, lcPin1, lcPin2, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a0 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s (lcPin7 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a1 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a2 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a3 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a4 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a5 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2a6 : lcUAtom 156 7 1 lcBi743n1p7q9c1h2s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9c1h2 : lcUFast 156 8 1 ((lcPin7 ||| lcPin9) :: lcPin9 :: ((lcStock743.erase lcPin7).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi743n1p7q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi743n1p7q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi743n1p7q9c1h2a0
  · exact lcBi743n1p7q9c1h2a1
  · exact lcBi743n1p7q9c1h2a2
  · exact lcBi743n1p7q9c1h2a3
  · exact lcBi743n1p7q9c1h2a4
  · exact lcBi743n1p7q9c1h2a5
  · exact lcBi743n1p7q9c1h2a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi743n1p7q9 : lcUBinaryAt 156 8 1 lcStock743 lcPin7 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi743n1p7q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p7 : lcUAtom 156 8 1 lcStock743 lcPin7 = false := by
  apply lcUAtomSplit lcUn743n1p7
  intro b hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi743n1p7q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n1p9 : lcUAtom 156 8 1 lcStock743 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed743n1 : lcUFast 156 9 1 lcStock743 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt743n1p0
  · exact lcAt743n1p1
  · exact lcAt743n1p2
  · exact lcAt743n1p5
  · exact lcAt743n1p6
  · exact lcAt743n1p7
  · exact lcAt743n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p0 : lcUAtom 156 8 2 lcStock743 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p1 : lcUAtom 156 8 2 lcStock743 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p2 : lcUAtom 156 8 2 lcStock743 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p5 : lcUAtom 156 8 2 lcStock743 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p6 : lcUAtom 156 8 2 lcStock743 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p7 : lcUAtom 156 8 2 lcStock743 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt743n2p9 : lcUAtom 156 8 2 lcStock743 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed743n2 : lcUFast 156 9 2 lcStock743 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock743, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt743n2p0
  · exact lcAt743n2p1
  · exact lcAt743n2p2
  · exact lcAt743n2p5
  · exact lcAt743n2p6
  · exact lcAt743n2p7
  · exact lcAt743n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed743n3 : lcUFast 156 9 3 lcStock743 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed751n1 : lcUFast 156 9 1 lcStock751 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed751n2 : lcUFast 156 9 2 lcStock751 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed759n1 : lcUFast 156 9 1 lcStock759 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed759n2 : lcUFast 156 9 2 lcStock759 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p0 : lcUAtom 156 8 1 lcStock761 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn761n1p3 : lcUUnaryAt 156 8 1 lcStock761 lcPin3 = false := by decide +kernel

def lcBi761n1p3q4c1h0s : List Nat := [(lcPin3 ||| lcPin4), lcPin0, lcPin5, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a0 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a1 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a2 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a3 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a4 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0a5 : lcUAtom 156 7 1 lcBi761n1p3q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4c1h0 : lcUFast 156 8 1 ((lcPin3 ||| lcPin4) :: ((lcStock761.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi761n1p3q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p3q4c1h0a0
  · exact lcBi761n1p3q4c1h0a1
  · exact lcBi761n1p3q4c1h0a2
  · exact lcBi761n1p3q4c1h0a3
  · exact lcBi761n1p3q4c1h0a4
  · exact lcBi761n1p3q4c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q4 : lcUBinaryAt 156 8 1 lcStock761 lcPin3 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p3q4c1h0]
  decide +kernel

def lcBi761n1p3q9c1h0s : List Nat := [(lcPin3 ||| lcPin9), lcPin0, lcPin4, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a0 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s (lcPin3 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a1 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a2 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a3 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a4 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0a5 : lcUAtom 156 7 1 lcBi761n1p3q9c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9c1h0 : lcUFast 156 8 1 ((lcPin3 ||| lcPin9) :: ((lcStock761.erase lcPin3).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi761n1p3q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p3q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p3q9c1h0a0
  · exact lcBi761n1p3q9c1h0a1
  · exact lcBi761n1p3q9c1h0a2
  · exact lcBi761n1p3q9c1h0a3
  · exact lcBi761n1p3q9c1h0a4
  · exact lcBi761n1p3q9c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p3q9 : lcUBinaryAt 156 8 1 lcStock761 lcPin3 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p3q9c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p3 : lcUAtom 156 8 1 lcStock761 lcPin3 = false := by
  apply lcUAtomSplit lcUn761n1p3
  intro b hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi761n1p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi761n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p4 : lcUAtom 156 8 1 lcStock761 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn761n1p5 : lcUUnaryAt 156 8 1 lcStock761 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q0 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q3 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q4 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin4 = false := by decide +kernel

def lcBi761n1p5q6c1h1s : List Nat := [(lcPin5 ||| lcPin6), lcPin5, lcPin0, lcPin3, lcPin4, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a0 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s (lcPin5 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a1 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a2 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a3 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a4 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a5 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1a6 : lcUAtom 156 7 1 lcBi761n1p5q6c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin6) :: lcPin5 :: ((lcStock761.erase lcPin5).erase lcPin6)) = false := by
  change lcUFast 156 8 1 lcBi761n1p5q6c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p5q6c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p5q6c1h1a0
  · exact lcBi761n1p5q6c1h1a1
  · exact lcBi761n1p5q6c1h1a2
  · exact lcBi761n1p5q6c1h1a3
  · exact lcBi761n1p5q6c1h1a4
  · exact lcBi761n1p5q6c1h1a5
  · exact lcBi761n1p5q6c1h1a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q6 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p5q6c1h1]
  decide +kernel

def lcBi761n1p5q7c1h1s : List Nat := [(lcPin5 ||| lcPin7), lcPin5, lcPin0, lcPin3, lcPin4, lcPin6, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a0 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s (lcPin5 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a1 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a2 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a3 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a4 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a5 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1a6 : lcUAtom 156 7 1 lcBi761n1p5q7c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin7) :: lcPin5 :: ((lcStock761.erase lcPin5).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi761n1p5q7c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p5q7c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p5q7c1h1a0
  · exact lcBi761n1p5q7c1h1a1
  · exact lcBi761n1p5q7c1h1a2
  · exact lcBi761n1p5q7c1h1a3
  · exact lcBi761n1p5q7c1h1a4
  · exact lcBi761n1p5q7c1h1a5
  · exact lcBi761n1p5q7c1h1a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q7 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p5q7c1h1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p5q9 : lcUBinaryAt 156 8 1 lcStock761 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p5 : lcUAtom 156 8 1 lcStock761 lcPin5 = false := by
  apply lcUAtomSplit lcUn761n1p5
  intro b hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p5q0
  · exact lcBi761n1p5q3
  · exact lcBi761n1p5q4
  · decide +kernel
  · exact lcBi761n1p5q6
  · exact lcBi761n1p5q7
  · exact lcBi761n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn761n1p6 : lcUUnaryAt 156 8 1 lcStock761 lcPin6 = false := by decide +kernel

def lcBi761n1p6q7c1h0s : List Nat := [(lcPin6 ||| lcPin7), lcPin0, lcPin3, lcPin4, lcPin5, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a0 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s (lcPin6 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a1 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a2 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a3 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a4 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0a5 : lcUAtom 156 7 1 lcBi761n1p6q7c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7c1h0 : lcUFast 156 8 1 ((lcPin6 ||| lcPin7) :: ((lcStock761.erase lcPin6).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi761n1p6q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p6q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p6q7c1h0a0
  · exact lcBi761n1p6q7c1h0a1
  · exact lcBi761n1p6q7c1h0a2
  · exact lcBi761n1p6q7c1h0a3
  · exact lcBi761n1p6q7c1h0a4
  · exact lcBi761n1p6q7c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q7 : lcUBinaryAt 156 8 1 lcStock761 lcPin6 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p6q7c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p6q9 : lcUBinaryAt 156 8 1 lcStock761 lcPin6 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p6 : lcUAtom 156 8 1 lcStock761 lcPin6 = false := by
  apply lcUAtomSplit lcUn761n1p6
  intro b hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi761n1p6q7
  · exact lcBi761n1p6q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p7 : lcUAtom 156 8 1 lcStock761 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn761n1p9 : lcUUnaryAt 156 8 1 lcStock761 lcPin9 = false := by decide +kernel

def lcBi761n1p9q4c1h0s : List Nat := [(lcPin9 ||| lcPin4), lcPin0, lcPin3, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a0 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s (lcPin9 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a1 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a2 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a3 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a4 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0a5 : lcUAtom 156 7 1 lcBi761n1p9q4c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4c1h0 : lcUFast 156 8 1 ((lcPin9 ||| lcPin4) :: ((lcStock761.erase lcPin9).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi761n1p9q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi761n1p9q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi761n1p9q4c1h0a0
  · exact lcBi761n1p9q4c1h0a1
  · exact lcBi761n1p9q4c1h0a2
  · exact lcBi761n1p9q4c1h0a3
  · exact lcBi761n1p9q4c1h0a4
  · exact lcBi761n1p9q4c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n1p9q4 : lcUBinaryAt 156 8 1 lcStock761 lcPin9 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi761n1p9q4c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n1p9 : lcUAtom 156 8 1 lcStock761 lcPin9 = false := by
  apply lcUAtomSplit lcUn761n1p9
  intro b hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi761n1p9q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed761n1 : lcUFast 156 9 1 lcStock761 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt761n1p0
  · exact lcAt761n1p3
  · exact lcAt761n1p4
  · exact lcAt761n1p5
  · exact lcAt761n1p6
  · exact lcAt761n1p7
  · exact lcAt761n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p0 : lcUAtom 156 8 2 lcStock761 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn761n2p3 : lcUUnaryAt 156 8 2 lcStock761 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n2p3q4 : lcUBinaryAt 156 8 2 lcStock761 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi761n2p3q9 : lcUBinaryAt 156 8 2 lcStock761 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p3 : lcUAtom 156 8 2 lcStock761 lcPin3 = false := by
  apply lcUAtomSplit lcUn761n2p3
  intro b hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi761n2p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi761n2p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p4 : lcUAtom 156 8 2 lcStock761 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p5 : lcUAtom 156 8 2 lcStock761 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p6 : lcUAtom 156 8 2 lcStock761 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p7 : lcUAtom 156 8 2 lcStock761 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt761n2p9 : lcUAtom 156 8 2 lcStock761 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed761n2 : lcUFast 156 9 2 lcStock761 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock761, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt761n2p0
  · exact lcAt761n2p3
  · exact lcAt761n2p4
  · exact lcAt761n2p5
  · exact lcAt761n2p6
  · exact lcAt761n2p7
  · exact lcAt761n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed761n3 : lcUFast 156 9 3 lcStock761 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed763n1 : lcUFast 156 9 1 lcStock763 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed763n2 : lcUFast 156 9 2 lcStock763 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed765n1 : lcUFast 156 9 1 lcStock765 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed765n2 : lcUFast 156 9 2 lcStock765 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed766n1 : lcUFast 156 9 1 lcStock766 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed766n2 : lcUFast 156 9 2 lcStock766 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed767n1 : lcUFast 156 9 1 lcStock767 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n1p0 : lcUUnaryAt 156 8 1 lcStock807 lcPin0 = false := by decide +kernel

def lcBi807n1p0q1c1h1s : List Nat := [(lcPin0 ||| lcPin1), lcPin0, lcPin2, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a0 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s (lcPin0 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a1 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a2 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a3 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a4 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1a5 : lcUAtom 156 7 1 lcBi807n1p0q1c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin1) :: lcPin0 :: ((lcStock807.erase lcPin0).erase lcPin1)) = false := by
  change lcUFast 156 8 1 lcBi807n1p0q1c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p0q1c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p0q1c1h1a0
  · exact lcBi807n1p0q1c1h1a1
  · exact lcBi807n1p0q1c1h1a2
  · exact lcBi807n1p0q1c1h1a3
  · exact lcBi807n1p0q1c1h1a4
  · exact lcBi807n1p0q1c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1c1h2 : lcUFast 156 8 1 ((lcPin0 ||| lcPin1) :: lcPin1 :: ((lcStock807.erase lcPin0).erase lcPin1)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q1 : lcUBinaryAt 156 8 1 lcStock807 lcPin0 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p0q1c1h1, lcBi807n1p0q1c1h2]
  decide +kernel

def lcBi807n1p0q2c1h1s : List Nat := [(lcPin0 ||| lcPin2), lcPin0, lcPin1, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a0 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s (lcPin0 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a1 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a2 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a3 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a4 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1a5 : lcUAtom 156 7 1 lcBi807n1p0q2c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin2) :: lcPin0 :: ((lcStock807.erase lcPin0).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi807n1p0q2c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p0q2c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p0q2c1h1a0
  · exact lcBi807n1p0q2c1h1a1
  · exact lcBi807n1p0q2c1h1a2
  · exact lcBi807n1p0q2c1h1a3
  · exact lcBi807n1p0q2c1h1a4
  · exact lcBi807n1p0q2c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2c1h2 : lcUFast 156 8 1 ((lcPin0 ||| lcPin2) :: lcPin2 :: ((lcStock807.erase lcPin0).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q2 : lcUBinaryAt 156 8 1 lcStock807 lcPin0 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p0q2c1h1, lcBi807n1p0q2c1h2]
  decide +kernel

def lcBi807n1p0q8c1h2s : List Nat := [(lcPin0 ||| lcPin8), lcPin8, lcPin1, lcPin2, lcPin5, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a0 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s (lcPin0 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a1 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a2 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a3 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a4 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2a5 : lcUAtom 156 7 1 lcBi807n1p0q8c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8c1h2 : lcUFast 156 8 1 ((lcPin0 ||| lcPin8) :: lcPin8 :: ((lcStock807.erase lcPin0).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi807n1p0q8c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p0q8c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p0q8c1h2a0
  · exact lcBi807n1p0q8c1h2a1
  · exact lcBi807n1p0q8c1h2a2
  · exact lcBi807n1p0q8c1h2a3
  · exact lcBi807n1p0q8c1h2a4
  · exact lcBi807n1p0q8c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q8 : lcUBinaryAt 156 8 1 lcStock807 lcPin0 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p0q8c1h2]
  decide +kernel

def lcBi807n1p0q9c1h1s : List Nat := [(lcPin0 ||| lcPin9), lcPin0, lcPin1, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a0 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s (lcPin0 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a1 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a2 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a3 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a4 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1a5 : lcUAtom 156 7 1 lcBi807n1p0q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin9) :: lcPin0 :: ((lcStock807.erase lcPin0).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p0q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p0q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p0q9c1h1a0
  · exact lcBi807n1p0q9c1h1a1
  · exact lcBi807n1p0q9c1h1a2
  · exact lcBi807n1p0q9c1h1a3
  · exact lcBi807n1p0q9c1h1a4
  · exact lcBi807n1p0q9c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p0q9 : lcUBinaryAt 156 8 1 lcStock807 lcPin0 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p0q9c1h1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p0 : lcUAtom 156 8 1 lcStock807 lcPin0 = false := by
  apply lcUAtomSplit lcUn807n1p0
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi807n1p0q1
  · exact lcBi807n1p0q2
  · decide +kernel
  · exact lcBi807n1p0q8
  · exact lcBi807n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n1p1 : lcUUnaryAt 156 8 1 lcStock807 lcPin1 = false := by decide +kernel

def lcBi807n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi807n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a1u : lcUUnaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a1b0 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin0 (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a1b3 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a1b4 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi807n1p1q2c1h0s lcPin0 = false := by
  apply lcUAtomSplit lcBi807n1p1q2c1h0a1u
  intro b hmem
  simp only [lcBi807n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q2c1h0a1b0
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p1q2c1h0a1b3
  · exact lcBi807n1p1q2c1h0a1b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2u : lcUUnaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2b0 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin5 (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2b1 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2b3 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2b4 : lcUBinaryAt 156 7 1 lcBi807n1p1q2c1h0s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi807n1p1q2c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p1q2c1h0a2u
  intro b hmem
  simp only [lcBi807n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q2c1h0a2b0
  · exact lcBi807n1p1q2c1h0a2b1
  · decide +kernel
  · exact lcBi807n1p1q2c1h0a2b3
  · exact lcBi807n1p1q2c1h0a2b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi807n1p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi807n1p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock807.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q2c1h0a0
  · exact lcBi807n1p1q2c1h0a1
  · exact lcBi807n1p1q2c1h0a2
  · exact lcBi807n1p1q2c1h0a3
  · exact lcBi807n1p1q2c1h0a4


def lcBi807n1p1q2c1h1s : List Nat := [(lcPin1 ||| lcPin2), lcPin1, lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a0 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a1 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a2 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a3 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a4 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1a5 : lcUAtom 156 7 1 lcBi807n1p1q2c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h1 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: lcPin1 :: ((lcStock807.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q2c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q2c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q2c1h1a0
  · exact lcBi807n1p1q2c1h1a1
  · exact lcBi807n1p1q2c1h1a2
  · exact lcBi807n1p1q2c1h1a3
  · exact lcBi807n1p1q2c1h1a4
  · exact lcBi807n1p1q2c1h1a5


def lcBi807n1p1q2c1h2s : List Nat := [(lcPin1 ||| lcPin2), lcPin2, lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a0 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a1 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a2 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a3 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a4 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2a5 : lcUAtom 156 7 1 lcBi807n1p1q2c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2c1h2 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: lcPin2 :: ((lcStock807.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q2c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q2c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q2c1h2a0
  · exact lcBi807n1p1q2c1h2a1
  · exact lcBi807n1p1q2c1h2a2
  · exact lcBi807n1p1q2c1h2a3
  · exact lcBi807n1p1q2c1h2a4
  · exact lcBi807n1p1q2c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q2 : lcUBinaryAt 156 8 1 lcStock807 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p1q2c1h0, lcBi807n1p1q2c1h1, lcBi807n1p1q2c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q8 : lcUBinaryAt 156 8 1 lcStock807 lcPin1 lcPin8 = false := by decide +kernel

def lcBi807n1p1q9c1h0s : List Nat := [(lcPin1 ||| lcPin9), lcPin0, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a0 : lcUAtom 156 7 1 lcBi807n1p1q9c1h0s (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a1 : lcUAtom 156 7 1 lcBi807n1p1q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a2 : lcUAtom 156 7 1 lcBi807n1p1q9c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3u : lcUUnaryAt 156 7 1 lcBi807n1p1q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3b0 : lcUBinaryAt 156 7 1 lcBi807n1p1q9c1h0s lcPin5 (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3b1 : lcUBinaryAt 156 7 1 lcBi807n1p1q9c1h0s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3b2 : lcUBinaryAt 156 7 1 lcBi807n1p1q9c1h0s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3b4 : lcUBinaryAt 156 7 1 lcBi807n1p1q9c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a3 : lcUAtom 156 7 1 lcBi807n1p1q9c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p1q9c1h0a3u
  intro b hmem
  simp only [lcBi807n1p1q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q9c1h0a3b0
  · exact lcBi807n1p1q9c1h0a3b1
  · exact lcBi807n1p1q9c1h0a3b2
  · decide +kernel
  · exact lcBi807n1p1q9c1h0a3b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0a4 : lcUAtom 156 7 1 lcBi807n1p1q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin9) :: ((lcStock807.erase lcPin1).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q9c1h0a0
  · exact lcBi807n1p1q9c1h0a1
  · exact lcBi807n1p1q9c1h0a2
  · exact lcBi807n1p1q9c1h0a3
  · exact lcBi807n1p1q9c1h0a4


def lcBi807n1p1q9c1h1s : List Nat := [(lcPin1 ||| lcPin9), lcPin1, lcPin0, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a0 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a1 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a2 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a3 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a4 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1a5 : lcUAtom 156 7 1 lcBi807n1p1q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h1 : lcUFast 156 8 1 ((lcPin1 ||| lcPin9) :: lcPin1 :: ((lcStock807.erase lcPin1).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q9c1h1a0
  · exact lcBi807n1p1q9c1h1a1
  · exact lcBi807n1p1q9c1h1a2
  · exact lcBi807n1p1q9c1h1a3
  · exact lcBi807n1p1q9c1h1a4
  · exact lcBi807n1p1q9c1h1a5


def lcBi807n1p1q9c1h2s : List Nat := [(lcPin1 ||| lcPin9), lcPin9, lcPin0, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a0 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a1 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a2 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a3 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a4 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2a5 : lcUAtom 156 7 1 lcBi807n1p1q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9c1h2 : lcUFast 156 8 1 ((lcPin1 ||| lcPin9) :: lcPin9 :: ((lcStock807.erase lcPin1).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p1q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p1q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p1q9c1h2a0
  · exact lcBi807n1p1q9c1h2a1
  · exact lcBi807n1p1q9c1h2a2
  · exact lcBi807n1p1q9c1h2a3
  · exact lcBi807n1p1q9c1h2a4
  · exact lcBi807n1p1q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p1q9 : lcUBinaryAt 156 8 1 lcStock807 lcPin1 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p1q9c1h0, lcBi807n1p1q9c1h1, lcBi807n1p1q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p1 : lcUAtom 156 8 1 lcStock807 lcPin1 = false := by
  apply lcUAtomSplit lcUn807n1p1
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p1q2
  · decide +kernel
  · exact lcBi807n1p1q8
  · exact lcBi807n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n1p2 : lcUUnaryAt 156 8 1 lcStock807 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q8 : lcUBinaryAt 156 8 1 lcStock807 lcPin2 lcPin8 = false := by decide +kernel

def lcBi807n1p2q9c1h0s : List Nat := [(lcPin2 ||| lcPin9), lcPin0, lcPin1, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a0 : lcUAtom 156 7 1 lcBi807n1p2q9c1h0s (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a1 : lcUAtom 156 7 1 lcBi807n1p2q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a2 : lcUAtom 156 7 1 lcBi807n1p2q9c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3u : lcUUnaryAt 156 7 1 lcBi807n1p2q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3b0 : lcUBinaryAt 156 7 1 lcBi807n1p2q9c1h0s lcPin5 (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3b1 : lcUBinaryAt 156 7 1 lcBi807n1p2q9c1h0s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3b2 : lcUBinaryAt 156 7 1 lcBi807n1p2q9c1h0s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3b4 : lcUBinaryAt 156 7 1 lcBi807n1p2q9c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a3 : lcUAtom 156 7 1 lcBi807n1p2q9c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p2q9c1h0a3u
  intro b hmem
  simp only [lcBi807n1p2q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p2q9c1h0a3b0
  · exact lcBi807n1p2q9c1h0a3b1
  · exact lcBi807n1p2q9c1h0a3b2
  · decide +kernel
  · exact lcBi807n1p2q9c1h0a3b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0a4 : lcUAtom 156 7 1 lcBi807n1p2q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h0 : lcUFast 156 8 1 ((lcPin2 ||| lcPin9) :: ((lcStock807.erase lcPin2).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p2q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p2q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p2q9c1h0a0
  · exact lcBi807n1p2q9c1h0a1
  · exact lcBi807n1p2q9c1h0a2
  · exact lcBi807n1p2q9c1h0a3
  · exact lcBi807n1p2q9c1h0a4


def lcBi807n1p2q9c1h1s : List Nat := [(lcPin2 ||| lcPin9), lcPin2, lcPin0, lcPin1, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a0 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a1 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a2 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a3 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a4 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1a5 : lcUAtom 156 7 1 lcBi807n1p2q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h1 : lcUFast 156 8 1 ((lcPin2 ||| lcPin9) :: lcPin2 :: ((lcStock807.erase lcPin2).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p2q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p2q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p2q9c1h1a0
  · exact lcBi807n1p2q9c1h1a1
  · exact lcBi807n1p2q9c1h1a2
  · exact lcBi807n1p2q9c1h1a3
  · exact lcBi807n1p2q9c1h1a4
  · exact lcBi807n1p2q9c1h1a5


def lcBi807n1p2q9c1h2s : List Nat := [(lcPin2 ||| lcPin9), lcPin9, lcPin0, lcPin1, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a0 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a1 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a2 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a3 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a4 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2a5 : lcUAtom 156 7 1 lcBi807n1p2q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9c1h2 : lcUFast 156 8 1 ((lcPin2 ||| lcPin9) :: lcPin9 :: ((lcStock807.erase lcPin2).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p2q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p2q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p2q9c1h2a0
  · exact lcBi807n1p2q9c1h2a1
  · exact lcBi807n1p2q9c1h2a2
  · exact lcBi807n1p2q9c1h2a3
  · exact lcBi807n1p2q9c1h2a4
  · exact lcBi807n1p2q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p2q9 : lcUBinaryAt 156 8 1 lcStock807 lcPin2 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p2q9c1h0, lcBi807n1p2q9c1h1, lcBi807n1p2q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p2 : lcUAtom 156 8 1 lcStock807 lcPin2 = false := by
  apply lcUAtomSplit lcUn807n1p2
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p2q8
  · exact lcBi807n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n1p5 : lcUUnaryAt 156 8 1 lcStock807 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c0h3 : lcUFast 156 8 1 ((lcPin5 &&& lcPin0) :: lcStock807) = false := by decide +kernel

def lcBi807n1p5q0c1h3s : List Nat := [(lcPin5 ||| lcPin0), lcPin0, lcPin1, lcPin2, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a0 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s (lcPin5 ||| lcPin0) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a1 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a2 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a3 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a4 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a5 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3a6 : lcUAtom 156 7 1 lcBi807n1p5q0c1h3s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin0) :: lcStock807) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q0c1h3s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q0c1h3s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q0c1h3a0
  · exact lcBi807n1p5q0c1h3a1
  · exact lcBi807n1p5q0c1h3a2
  · exact lcBi807n1p5q0c1h3a3
  · exact lcBi807n1p5q0c1h3a4
  · exact lcBi807n1p5q0c1h3a5
  · exact lcBi807n1p5q0c1h3a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q0 : lcUBinaryAt 156 8 1 lcStock807 lcPin5 lcPin0 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p5q0c0h3, lcBi807n1p5q0c1h3]
  decide +kernel

def lcBi807n1p5q1c1h1s : List Nat := [(lcPin5 ||| lcPin1), lcPin5, lcPin0, lcPin2, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a0 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s (lcPin5 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1u : lcUUnaryAt 156 7 1 lcBi807n1p5q1c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1b2 : lcUBinaryAt 156 7 1 lcBi807n1p5q1c1h1s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1b3 : lcUBinaryAt 156 7 1 lcBi807n1p5q1c1h1s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1b4 : lcUBinaryAt 156 7 1 lcBi807n1p5q1c1h1s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1b5 : lcUBinaryAt 156 7 1 lcBi807n1p5q1c1h1s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a1 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p5q1c1h1a1u
  intro b hmem
  simp only [lcBi807n1p5q1c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p5q1c1h1a1b2
  · exact lcBi807n1p5q1c1h1a1b3
  · exact lcBi807n1p5q1c1h1a1b4
  · exact lcBi807n1p5q1c1h1a1b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a2 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a3 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a4 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1a5 : lcUAtom 156 7 1 lcBi807n1p5q1c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin1) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin1)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q1c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q1c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q1c1h1a0
  · exact lcBi807n1p5q1c1h1a1
  · exact lcBi807n1p5q1c1h1a2
  · exact lcBi807n1p5q1c1h1a3
  · exact lcBi807n1p5q1c1h1a4
  · exact lcBi807n1p5q1c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin1) :: lcStock807) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q1 : lcUBinaryAt 156 8 1 lcStock807 lcPin5 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p5q1c1h1, lcBi807n1p5q1c1h3]
  decide +kernel

def lcBi807n1p5q2c1h1s : List Nat := [(lcPin5 ||| lcPin2), lcPin5, lcPin0, lcPin1, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a0 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s (lcPin5 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1u : lcUUnaryAt 156 7 1 lcBi807n1p5q2c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1b2 : lcUBinaryAt 156 7 1 lcBi807n1p5q2c1h1s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1b3 : lcUBinaryAt 156 7 1 lcBi807n1p5q2c1h1s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1b4 : lcUBinaryAt 156 7 1 lcBi807n1p5q2c1h1s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1b5 : lcUBinaryAt 156 7 1 lcBi807n1p5q2c1h1s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a1 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p5q2c1h1a1u
  intro b hmem
  simp only [lcBi807n1p5q2c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p5q2c1h1a1b2
  · exact lcBi807n1p5q2c1h1a1b3
  · exact lcBi807n1p5q2c1h1a1b4
  · exact lcBi807n1p5q2c1h1a1b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a2 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a3 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a4 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1a5 : lcUAtom 156 7 1 lcBi807n1p5q2c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin2) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q2c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q2c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q2c1h1a0
  · exact lcBi807n1p5q2c1h1a1
  · exact lcBi807n1p5q2c1h1a2
  · exact lcBi807n1p5q2c1h1a3
  · exact lcBi807n1p5q2c1h1a4
  · exact lcBi807n1p5q2c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin2) :: lcStock807) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q2 : lcUBinaryAt 156 8 1 lcStock807 lcPin5 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p5q2c1h1, lcBi807n1p5q2c1h3]
  decide +kernel

def lcBi807n1p5q8c1h1s : List Nat := [(lcPin5 ||| lcPin8), lcPin5, lcPin0, lcPin1, lcPin2, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a0 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1u : lcUUnaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1b2 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1b3 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1b4 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1b5 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a1 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n1p5q8c1h1a1u
  intro b hmem
  simp only [lcBi807n1p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p5q8c1h1a1b2
  · exact lcBi807n1p5q8c1h1a1b3
  · exact lcBi807n1p5q8c1h1a1b4
  · exact lcBi807n1p5q8c1h1a1b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a2 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a3u : lcUUnaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a3b4 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a3b5 : lcUBinaryAt 156 7 1 lcBi807n1p5q8c1h1s lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a3 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s lcPin1 = false := by
  apply lcUAtomSplit lcBi807n1p5q8c1h1a3u
  intro b hmem
  simp only [lcBi807n1p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p5q8c1h1a3b4
  · exact lcBi807n1p5q8c1h1a3b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a4 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1a5 : lcUAtom 156 7 1 lcBi807n1p5q8c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q8c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q8c1h1a0
  · exact lcBi807n1p5q8c1h1a1
  · exact lcBi807n1p5q8c1h1a2
  · exact lcBi807n1p5q8c1h1a3
  · exact lcBi807n1p5q8c1h1a4
  · exact lcBi807n1p5q8c1h1a5


def lcBi807n1p5q8c1h2s : List Nat := [(lcPin5 ||| lcPin8), lcPin8, lcPin0, lcPin1, lcPin2, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a0 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a1 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a2 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a3 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a4 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2a5 : lcUAtom 156 7 1 lcBi807n1p5q8c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin8 :: ((lcStock807.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q8c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q8c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q8c1h2a0
  · exact lcBi807n1p5q8c1h2a1
  · exact lcBi807n1p5q8c1h2a2
  · exact lcBi807n1p5q8c1h2a3
  · exact lcBi807n1p5q8c1h2a4
  · exact lcBi807n1p5q8c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcStock807) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q8 : lcUBinaryAt 156 8 1 lcStock807 lcPin5 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p5q8c1h1, lcBi807n1p5q8c1h2, lcBi807n1p5q8c1h3]
  decide +kernel

def lcBi807n1p5q9c1h1s : List Nat := [(lcPin5 ||| lcPin9), lcPin5, lcPin0, lcPin1, lcPin2, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a0 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a1 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a2 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a3u : lcUUnaryAt 156 7 1 lcBi807n1p5q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a3b0 : lcUBinaryAt 156 7 1 lcBi807n1p5q9c1h1s lcPin1 (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a3b4 : lcUBinaryAt 156 7 1 lcBi807n1p5q9c1h1s lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a3 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s lcPin1 = false := by
  apply lcUAtomSplit lcBi807n1p5q9c1h1a3u
  intro b hmem
  simp only [lcBi807n1p5q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q9c1h1a3b0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p5q9c1h1a3b4
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a4 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1a5 : lcUAtom 156 7 1 lcBi807n1p5q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q9c1h1a0
  · exact lcBi807n1p5q9c1h1a1
  · exact lcBi807n1p5q9c1h1a2
  · exact lcBi807n1p5q9c1h1a3
  · exact lcBi807n1p5q9c1h1a4
  · exact lcBi807n1p5q9c1h1a5


def lcBi807n1p5q9c1h2s : List Nat := [(lcPin5 ||| lcPin9), lcPin9, lcPin0, lcPin1, lcPin2, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a0 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a1 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a2 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a3 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a4 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2a5 : lcUAtom 156 7 1 lcBi807n1p5q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcPin9 :: ((lcStock807.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q9c1h2a0
  · exact lcBi807n1p5q9c1h2a1
  · exact lcBi807n1p5q9c1h2a2
  · exact lcBi807n1p5q9c1h2a3
  · exact lcBi807n1p5q9c1h2a4
  · exact lcBi807n1p5q9c1h2a5


def lcBi807n1p5q9c1h3s : List Nat := [(lcPin5 ||| lcPin9), lcPin0, lcPin1, lcPin2, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a0 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a1 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a2 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a3 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a4 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a5 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3a6 : lcUAtom 156 7 1 lcBi807n1p5q9c1h3s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcStock807) = false := by
  change lcUFast 156 8 1 lcBi807n1p5q9c1h3s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p5q9c1h3s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q9c1h3a0
  · exact lcBi807n1p5q9c1h3a1
  · exact lcBi807n1p5q9c1h3a2
  · exact lcBi807n1p5q9c1h3a3
  · exact lcBi807n1p5q9c1h3a4
  · exact lcBi807n1p5q9c1h3a5
  · exact lcBi807n1p5q9c1h3a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p5q9 : lcUBinaryAt 156 8 1 lcStock807 lcPin5 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p5q9c1h1, lcBi807n1p5q9c1h2, lcBi807n1p5q9c1h3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p5 : lcUAtom 156 8 1 lcStock807 lcPin5 = false := by
  apply lcUAtomSplit lcUn807n1p5
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p5q0
  · exact lcBi807n1p5q1
  · exact lcBi807n1p5q2
  · decide +kernel
  · exact lcBi807n1p5q8
  · exact lcBi807n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n1p8 : lcUUnaryAt 156 8 1 lcStock807 lcPin8 = false := by decide +kernel

def lcBi807n1p8q9c1h1s : List Nat := [(lcPin8 ||| lcPin9), lcPin8, lcPin0, lcPin1, lcPin2, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a0 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a1 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a2 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a3 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a4 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1a5 : lcUAtom 156 7 1 lcBi807n1p8q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h1 : lcUFast 156 8 1 ((lcPin8 ||| lcPin9) :: lcPin8 :: ((lcStock807.erase lcPin8).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p8q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p8q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p8q9c1h1a0
  · exact lcBi807n1p8q9c1h1a1
  · exact lcBi807n1p8q9c1h1a2
  · exact lcBi807n1p8q9c1h1a3
  · exact lcBi807n1p8q9c1h1a4
  · exact lcBi807n1p8q9c1h1a5


def lcBi807n1p8q9c1h2s : List Nat := [(lcPin8 ||| lcPin9), lcPin9, lcPin0, lcPin1, lcPin2, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a0 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a1 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a2 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a3 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a4 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2a5 : lcUAtom 156 7 1 lcBi807n1p8q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9c1h2 : lcUFast 156 8 1 ((lcPin8 ||| lcPin9) :: lcPin9 :: ((lcStock807.erase lcPin8).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi807n1p8q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n1p8q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n1p8q9c1h2a0
  · exact lcBi807n1p8q9c1h2a1
  · exact lcBi807n1p8q9c1h2a2
  · exact lcBi807n1p8q9c1h2a3
  · exact lcBi807n1p8q9c1h2a4
  · exact lcBi807n1p8q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n1p8q9 : lcUBinaryAt 156 8 1 lcStock807 lcPin8 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n1p8q9c1h1, lcBi807n1p8q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p8 : lcUAtom 156 8 1 lcStock807 lcPin8 = false := by
  apply lcUAtomSplit lcUn807n1p8
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n1p8q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n1p9 : lcUAtom 156 8 1 lcStock807 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed807n1 : lcUFast 156 9 1 lcStock807 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt807n1p0
  · exact lcAt807n1p1
  · exact lcAt807n1p2
  · exact lcAt807n1p5
  · exact lcAt807n1p8
  · exact lcAt807n1p9


def lcUn807n2p0c2h0s : List Nat := [(lcPin0 ^^^ lcMask 156), lcPin1, lcPin2, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a0 : lcUAtom 156 7 1 lcUn807n2p0c2h0s (lcPin0 ^^^ lcMask 156) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a1 : lcUAtom 156 7 1 lcUn807n2p0c2h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a2 : lcUAtom 156 7 1 lcUn807n2p0c2h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3u : lcUUnaryAt 156 7 1 lcUn807n2p0c2h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3b1 : lcUBinaryAt 156 7 1 lcUn807n2p0c2h0s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3b2 : lcUBinaryAt 156 7 1 lcUn807n2p0c2h0s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3b4 : lcUBinaryAt 156 7 1 lcUn807n2p0c2h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3b5 : lcUBinaryAt 156 7 1 lcUn807n2p0c2h0s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a3 : lcUAtom 156 7 1 lcUn807n2p0c2h0s lcPin5 = false := by
  apply lcUAtomSplit lcUn807n2p0c2h0a3u
  intro b hmem
  simp only [lcUn807n2p0c2h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcUn807n2p0c2h0a3b1
  · exact lcUn807n2p0c2h0a3b2
  · decide +kernel
  · exact lcUn807n2p0c2h0a3b4
  · exact lcUn807n2p0c2h0a3b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a4 : lcUAtom 156 7 1 lcUn807n2p0c2h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0a5 : lcUAtom 156 7 1 lcUn807n2p0c2h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0c2h0 : lcUFast 156 8 1 ((lcPin0 ^^^ lcMask 156) :: (lcStock807.erase lcPin0)) = false := by
  change lcUFast 156 8 1 lcUn807n2p0c2h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcUn807n2p0c2h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcUn807n2p0c2h0a0
  · exact lcUn807n2p0c2h0a1
  · exact lcUn807n2p0c2h0a2
  · exact lcUn807n2p0c2h0a3
  · exact lcUn807n2p0c2h0a4
  · exact lcUn807n2p0c2h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p0 : lcUUnaryAt 156 8 2 lcStock807 lcPin0 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcUn807n2p0c2h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p0q1 : lcUBinaryAt 156 8 2 lcStock807 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p0q2 : lcUBinaryAt 156 8 2 lcStock807 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p0q8 : lcUBinaryAt 156 8 2 lcStock807 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p0q9 : lcUBinaryAt 156 8 2 lcStock807 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p0 : lcUAtom 156 8 2 lcStock807 lcPin0 = false := by
  apply lcUAtomSplit lcUn807n2p0
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi807n2p0q1
  · exact lcBi807n2p0q2
  · decide +kernel
  · exact lcBi807n2p0q8
  · exact lcBi807n2p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p1 : lcUUnaryAt 156 8 2 lcStock807 lcPin1 = false := by decide +kernel

def lcBi807n2p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a0 : lcUAtom 156 7 2 lcBi807n2p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a1 : lcUAtom 156 7 2 lcBi807n2p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a2u : lcUUnaryAt 156 7 2 lcBi807n2p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a2b0 : lcUBinaryAt 156 7 2 lcBi807n2p1q2c1h0s lcPin5 (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a2b3 : lcUBinaryAt 156 7 2 lcBi807n2p1q2c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a2b4 : lcUBinaryAt 156 7 2 lcBi807n2p1q2c1h0s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a2 : lcUAtom 156 7 2 lcBi807n2p1q2c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n2p1q2c1h0a2u
  intro b hmem
  simp only [lcBi807n2p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p1q2c1h0a2b0
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p1q2c1h0a2b3
  · exact lcBi807n2p1q2c1h0a2b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a3 : lcUAtom 156 7 2 lcBi807n2p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0a4 : lcUAtom 156 7 2 lcBi807n2p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2c1h0 : lcUFast 156 8 2 ((lcPin1 ||| lcPin2) :: ((lcStock807.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 2 lcBi807n2p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p1q2c1h0a0
  · exact lcBi807n2p1q2c1h0a1
  · exact lcBi807n2p1q2c1h0a2
  · exact lcBi807n2p1q2c1h0a3
  · exact lcBi807n2p1q2c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q2 : lcUBinaryAt 156 8 2 lcStock807 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p1q2c1h0]
  decide +kernel

def lcBi807n2p1q9c1h0s : List Nat := [(lcPin1 ||| lcPin9), lcPin0, lcPin2, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a0 : lcUAtom 156 7 2 lcBi807n2p1q9c1h0s (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a1 : lcUAtom 156 7 2 lcBi807n2p1q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a2 : lcUAtom 156 7 2 lcBi807n2p1q9c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a3u : lcUUnaryAt 156 7 2 lcBi807n2p1q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a3b0 : lcUBinaryAt 156 7 2 lcBi807n2p1q9c1h0s lcPin5 (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a3b2 : lcUBinaryAt 156 7 2 lcBi807n2p1q9c1h0s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a3b4 : lcUBinaryAt 156 7 2 lcBi807n2p1q9c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a3 : lcUAtom 156 7 2 lcBi807n2p1q9c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n2p1q9c1h0a3u
  intro b hmem
  simp only [lcBi807n2p1q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p1q9c1h0a3b0
  · decide +kernel
  · exact lcBi807n2p1q9c1h0a3b2
  · decide +kernel
  · exact lcBi807n2p1q9c1h0a3b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0a4 : lcUAtom 156 7 2 lcBi807n2p1q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9c1h0 : lcUFast 156 8 2 ((lcPin1 ||| lcPin9) :: ((lcStock807.erase lcPin1).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi807n2p1q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p1q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p1q9c1h0a0
  · exact lcBi807n2p1q9c1h0a1
  · exact lcBi807n2p1q9c1h0a2
  · exact lcBi807n2p1q9c1h0a3
  · exact lcBi807n2p1q9c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p1q9 : lcUBinaryAt 156 8 2 lcStock807 lcPin1 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p1q9c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p1 : lcUAtom 156 8 2 lcStock807 lcPin1 = false := by
  apply lcUAtomSplit lcUn807n2p1
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p1q2
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p2 : lcUUnaryAt 156 8 2 lcStock807 lcPin2 = false := by decide +kernel

def lcBi807n2p2q9c1h0s : List Nat := [(lcPin2 ||| lcPin9), lcPin0, lcPin1, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a0 : lcUAtom 156 7 2 lcBi807n2p2q9c1h0s (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a1 : lcUAtom 156 7 2 lcBi807n2p2q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a2 : lcUAtom 156 7 2 lcBi807n2p2q9c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a3u : lcUUnaryAt 156 7 2 lcBi807n2p2q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a3b0 : lcUBinaryAt 156 7 2 lcBi807n2p2q9c1h0s lcPin5 (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a3b2 : lcUBinaryAt 156 7 2 lcBi807n2p2q9c1h0s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a3b4 : lcUBinaryAt 156 7 2 lcBi807n2p2q9c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a3 : lcUAtom 156 7 2 lcBi807n2p2q9c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n2p2q9c1h0a3u
  intro b hmem
  simp only [lcBi807n2p2q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p2q9c1h0a3b0
  · decide +kernel
  · exact lcBi807n2p2q9c1h0a3b2
  · decide +kernel
  · exact lcBi807n2p2q9c1h0a3b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0a4 : lcUAtom 156 7 2 lcBi807n2p2q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9c1h0 : lcUFast 156 8 2 ((lcPin2 ||| lcPin9) :: ((lcStock807.erase lcPin2).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi807n2p2q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p2q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p2q9c1h0a0
  · exact lcBi807n2p2q9c1h0a1
  · exact lcBi807n2p2q9c1h0a2
  · exact lcBi807n2p2q9c1h0a3
  · exact lcBi807n2p2q9c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p2q9 : lcUBinaryAt 156 8 2 lcStock807 lcPin2 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p2q9c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p2 : lcUAtom 156 8 2 lcStock807 lcPin2 = false := by
  apply lcUAtomSplit lcUn807n2p2
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p2q9


def lcUn807n2p5c2h0s : List Nat := [(lcPin5 ^^^ lcMask 156), lcPin0, lcPin1, lcPin2, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a0 : lcUAtom 156 7 1 lcUn807n2p5c2h0s (lcPin5 ^^^ lcMask 156) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a1 : lcUAtom 156 7 1 lcUn807n2p5c2h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a2 : lcUAtom 156 7 1 lcUn807n2p5c2h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a3 : lcUAtom 156 7 1 lcUn807n2p5c2h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a4 : lcUAtom 156 7 1 lcUn807n2p5c2h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0a5 : lcUAtom 156 7 1 lcUn807n2p5c2h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h0 : lcUFast 156 8 1 ((lcPin5 ^^^ lcMask 156) :: (lcStock807.erase lcPin5)) = false := by
  change lcUFast 156 8 1 lcUn807n2p5c2h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcUn807n2p5c2h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcUn807n2p5c2h0a0
  · exact lcUn807n2p5c2h0a1
  · exact lcUn807n2p5c2h0a2
  · exact lcUn807n2p5c2h0a3
  · exact lcUn807n2p5c2h0a4
  · exact lcUn807n2p5c2h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5c2h1 : lcUFast 156 8 1 ((lcPin5 ^^^ lcMask 156) :: lcStock807) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p5 : lcUUnaryAt 156 8 2 lcStock807 lcPin5 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcUn807n2p5c2h0, lcUn807n2p5c2h1]
  decide +kernel

def lcBi807n2p5q1c1h1s : List Nat := [(lcPin5 ||| lcPin1), lcPin5, lcPin0, lcPin2, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a0 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s (lcPin5 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a1 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a2 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a3 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a4 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1a5 : lcUAtom 156 7 2 lcBi807n2p5q1c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1c1h1 : lcUFast 156 8 2 ((lcPin5 ||| lcPin1) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin1)) = false := by
  change lcUFast 156 8 2 lcBi807n2p5q1c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p5q1c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p5q1c1h1a0
  · exact lcBi807n2p5q1c1h1a1
  · exact lcBi807n2p5q1c1h1a2
  · exact lcBi807n2p5q1c1h1a3
  · exact lcBi807n2p5q1c1h1a4
  · exact lcBi807n2p5q1c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q1 : lcUBinaryAt 156 8 2 lcStock807 lcPin5 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p5q1c1h1]
  decide +kernel

def lcBi807n2p5q2c1h1s : List Nat := [(lcPin5 ||| lcPin2), lcPin5, lcPin0, lcPin1, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a0 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s (lcPin5 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a1 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a2 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a3 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a4 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1a5 : lcUAtom 156 7 2 lcBi807n2p5q2c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2c1h1 : lcUFast 156 8 2 ((lcPin5 ||| lcPin2) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin2)) = false := by
  change lcUFast 156 8 2 lcBi807n2p5q2c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p5q2c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p5q2c1h1a0
  · exact lcBi807n2p5q2c1h1a1
  · exact lcBi807n2p5q2c1h1a2
  · exact lcBi807n2p5q2c1h1a3
  · exact lcBi807n2p5q2c1h1a4
  · exact lcBi807n2p5q2c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q2 : lcUBinaryAt 156 8 2 lcStock807 lcPin5 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p5q2c1h1]
  decide +kernel

def lcBi807n2p5q8c1h1s : List Nat := [(lcPin5 ||| lcPin8), lcPin5, lcPin0, lcPin1, lcPin2, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a0 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a1u : lcUUnaryAt 156 7 2 lcBi807n2p5q8c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a1b3 : lcUBinaryAt 156 7 2 lcBi807n2p5q8c1h1s lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a1b4 : lcUBinaryAt 156 7 2 lcBi807n2p5q8c1h1s lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a1b5 : lcUBinaryAt 156 7 2 lcBi807n2p5q8c1h1s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a1 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s lcPin5 = false := by
  apply lcUAtomSplit lcBi807n2p5q8c1h1a1u
  intro b hmem
  simp only [lcBi807n2p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p5q8c1h1a1b3
  · exact lcBi807n2p5q8c1h1a1b4
  · exact lcBi807n2p5q8c1h1a1b5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a2 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a3 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a4 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1a5 : lcUAtom 156 7 2 lcBi807n2p5q8c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h1 : lcUFast 156 8 2 ((lcPin5 ||| lcPin8) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 2 lcBi807n2p5q8c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p5q8c1h1a0
  · exact lcBi807n2p5q8c1h1a1
  · exact lcBi807n2p5q8c1h1a2
  · exact lcBi807n2p5q8c1h1a3
  · exact lcBi807n2p5q8c1h1a4
  · exact lcBi807n2p5q8c1h1a5


def lcBi807n2p5q8c1h2s : List Nat := [(lcPin5 ||| lcPin8), lcPin8, lcPin0, lcPin1, lcPin2, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a0 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a1 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a2 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a3 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a4 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2a5 : lcUAtom 156 7 2 lcBi807n2p5q8c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8c1h2 : lcUFast 156 8 2 ((lcPin5 ||| lcPin8) :: lcPin8 :: ((lcStock807.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 2 lcBi807n2p5q8c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p5q8c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p5q8c1h2a0
  · exact lcBi807n2p5q8c1h2a1
  · exact lcBi807n2p5q8c1h2a2
  · exact lcBi807n2p5q8c1h2a3
  · exact lcBi807n2p5q8c1h2a4
  · exact lcBi807n2p5q8c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q8 : lcUBinaryAt 156 8 2 lcStock807 lcPin5 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p5q8c1h1, lcBi807n2p5q8c1h2]
  decide +kernel

def lcBi807n2p5q9c1h1s : List Nat := [(lcPin5 ||| lcPin9), lcPin5, lcPin0, lcPin1, lcPin2, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a0 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a1 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a2 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a3 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a4 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1a5 : lcUAtom 156 7 2 lcBi807n2p5q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9c1h1 : lcUFast 156 8 2 ((lcPin5 ||| lcPin9) :: lcPin5 :: ((lcStock807.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi807n2p5q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi807n2p5q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi807n2p5q9c1h1a0
  · exact lcBi807n2p5q9c1h1a1
  · exact lcBi807n2p5q9c1h1a2
  · exact lcBi807n2p5q9c1h1a3
  · exact lcBi807n2p5q9c1h1a4
  · exact lcBi807n2p5q9c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p5q9 : lcUBinaryAt 156 8 2 lcStock807 lcPin5 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi807n2p5q9c1h1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p5 : lcUAtom 156 8 2 lcStock807 lcPin5 = false := by
  apply lcUAtomSplit lcUn807n2p5
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi807n2p5q1
  · exact lcBi807n2p5q2
  · decide +kernel
  · exact lcBi807n2p5q8
  · exact lcBi807n2p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n2p8 : lcUUnaryAt 156 8 2 lcStock807 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n2p8q9 : lcUBinaryAt 156 8 2 lcStock807 lcPin8 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p8 : lcUAtom 156 8 2 lcStock807 lcPin8 = false := by
  apply lcUAtomSplit lcUn807n2p8
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi807n2p8q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n2p9 : lcUAtom 156 8 2 lcStock807 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed807n2 : lcUFast 156 9 2 lcStock807 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt807n2p0
  · exact lcAt807n2p1
  · exact lcAt807n2p2
  · exact lcAt807n2p5
  · exact lcAt807n2p8
  · exact lcAt807n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p0 : lcUAtom 156 8 3 lcStock807 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn807n3p1 : lcUUnaryAt 156 8 3 lcStock807 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n3p1q2 : lcUBinaryAt 156 8 3 lcStock807 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi807n3p1q9 : lcUBinaryAt 156 8 3 lcStock807 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p1 : lcUAtom 156 8 3 lcStock807 lcPin1 = false := by
  apply lcUAtomSplit lcUn807n3p1
  intro b hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi807n3p1q2
  · decide +kernel
  · decide +kernel
  · exact lcBi807n3p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p2 : lcUAtom 156 8 3 lcStock807 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p5 : lcUAtom 156 8 3 lcStock807 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p8 : lcUAtom 156 8 3 lcStock807 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt807n3p9 : lcUAtom 156 8 3 lcStock807 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed807n3 : lcUFast 156 9 3 lcStock807 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock807, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt807n3p0
  · exact lcAt807n3p1
  · exact lcAt807n3p2
  · exact lcAt807n3p5
  · exact lcAt807n3p8
  · exact lcAt807n3p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed807n4 : lcUFast 156 9 4 lcStock807 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn815n1p0 : lcUUnaryAt 156 8 1 lcStock815 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p0q1 : lcUBinaryAt 156 8 1 lcStock815 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p0q2 : lcUBinaryAt 156 8 1 lcStock815 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p0q3 : lcUBinaryAt 156 8 1 lcStock815 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p0q8 : lcUBinaryAt 156 8 1 lcStock815 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p0q9 : lcUBinaryAt 156 8 1 lcStock815 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p0 : lcUAtom 156 8 1 lcStock815 lcPin0 = false := by
  apply lcUAtomSplit lcUn815n1p0
  intro b hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi815n1p0q1
  · exact lcBi815n1p0q2
  · exact lcBi815n1p0q3
  · decide +kernel
  · exact lcBi815n1p0q8
  · exact lcBi815n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn815n1p1 : lcUUnaryAt 156 8 1 lcStock815 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p1q2 : lcUBinaryAt 156 8 1 lcStock815 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p1q3 : lcUBinaryAt 156 8 1 lcStock815 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p1q9 : lcUBinaryAt 156 8 1 lcStock815 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p1 : lcUAtom 156 8 1 lcStock815 lcPin1 = false := by
  apply lcUAtomSplit lcUn815n1p1
  intro b hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi815n1p1q2
  · exact lcBi815n1p1q3
  · decide +kernel
  · decide +kernel
  · exact lcBi815n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn815n1p2 : lcUUnaryAt 156 8 1 lcStock815 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p2q3 : lcUBinaryAt 156 8 1 lcStock815 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p2q9 : lcUBinaryAt 156 8 1 lcStock815 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p2 : lcUAtom 156 8 1 lcStock815 lcPin2 = false := by
  apply lcUAtomSplit lcUn815n1p2
  intro b hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi815n1p2q3
  · decide +kernel
  · decide +kernel
  · exact lcBi815n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn815n1p3 : lcUUnaryAt 156 8 1 lcStock815 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p3q8 : lcUBinaryAt 156 8 1 lcStock815 lcPin3 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p3q9 : lcUBinaryAt 156 8 1 lcStock815 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p3 : lcUAtom 156 8 1 lcStock815 lcPin3 = false := by
  apply lcUAtomSplit lcUn815n1p3
  intro b hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi815n1p3q8
  · exact lcBi815n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn815n1p5 : lcUUnaryAt 156 8 1 lcStock815 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p5q1 : lcUBinaryAt 156 8 1 lcStock815 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p5q2 : lcUBinaryAt 156 8 1 lcStock815 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p5q3 : lcUBinaryAt 156 8 1 lcStock815 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p5q8 : lcUBinaryAt 156 8 1 lcStock815 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi815n1p5q9 : lcUBinaryAt 156 8 1 lcStock815 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p5 : lcUAtom 156 8 1 lcStock815 lcPin5 = false := by
  apply lcUAtomSplit lcUn815n1p5
  intro b hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi815n1p5q1
  · exact lcBi815n1p5q2
  · exact lcBi815n1p5q3
  · decide +kernel
  · exact lcBi815n1p5q8
  · exact lcBi815n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p8 : lcUAtom 156 8 1 lcStock815 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n1p9 : lcUAtom 156 8 1 lcStock815 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed815n1 : lcUFast 156 9 1 lcStock815 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt815n1p0
  · exact lcAt815n1p1
  · exact lcAt815n1p2
  · exact lcAt815n1p3
  · exact lcAt815n1p5
  · exact lcAt815n1p8
  · exact lcAt815n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p0 : lcUAtom 156 8 2 lcStock815 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p1 : lcUAtom 156 8 2 lcStock815 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p2 : lcUAtom 156 8 2 lcStock815 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p3 : lcUAtom 156 8 2 lcStock815 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p5 : lcUAtom 156 8 2 lcStock815 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p8 : lcUAtom 156 8 2 lcStock815 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt815n2p9 : lcUAtom 156 8 2 lcStock815 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed815n2 : lcUFast 156 9 2 lcStock815 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock815, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt815n2p0
  · exact lcAt815n2p1
  · exact lcAt815n2p2
  · exact lcAt815n2p3
  · exact lcAt815n2p5
  · exact lcAt815n2p8
  · exact lcAt815n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed815n3 : lcUFast 156 9 3 lcStock815 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn823n1p0 : lcUUnaryAt 156 8 1 lcStock823 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p0q1 : lcUBinaryAt 156 8 1 lcStock823 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p0q2 : lcUBinaryAt 156 8 1 lcStock823 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p0q4 : lcUBinaryAt 156 8 1 lcStock823 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p0q8 : lcUBinaryAt 156 8 1 lcStock823 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p0q9 : lcUBinaryAt 156 8 1 lcStock823 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p0 : lcUAtom 156 8 1 lcStock823 lcPin0 = false := by
  apply lcUAtomSplit lcUn823n1p0
  intro b hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi823n1p0q1
  · exact lcBi823n1p0q2
  · exact lcBi823n1p0q4
  · decide +kernel
  · exact lcBi823n1p0q8
  · exact lcBi823n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn823n1p1 : lcUUnaryAt 156 8 1 lcStock823 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p1q2 : lcUBinaryAt 156 8 1 lcStock823 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p1q4 : lcUBinaryAt 156 8 1 lcStock823 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p1q9 : lcUBinaryAt 156 8 1 lcStock823 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p1 : lcUAtom 156 8 1 lcStock823 lcPin1 = false := by
  apply lcUAtomSplit lcUn823n1p1
  intro b hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi823n1p1q2
  · exact lcBi823n1p1q4
  · decide +kernel
  · decide +kernel
  · exact lcBi823n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn823n1p2 : lcUUnaryAt 156 8 1 lcStock823 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p2q4 : lcUBinaryAt 156 8 1 lcStock823 lcPin2 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p2q9 : lcUBinaryAt 156 8 1 lcStock823 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p2 : lcUAtom 156 8 1 lcStock823 lcPin2 = false := by
  apply lcUAtomSplit lcUn823n1p2
  intro b hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi823n1p2q4
  · decide +kernel
  · decide +kernel
  · exact lcBi823n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p4 : lcUAtom 156 8 1 lcStock823 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn823n1p5 : lcUUnaryAt 156 8 1 lcStock823 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p5q1 : lcUBinaryAt 156 8 1 lcStock823 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p5q2 : lcUBinaryAt 156 8 1 lcStock823 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p5q4 : lcUBinaryAt 156 8 1 lcStock823 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p5q8 : lcUBinaryAt 156 8 1 lcStock823 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi823n1p5q9 : lcUBinaryAt 156 8 1 lcStock823 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p5 : lcUAtom 156 8 1 lcStock823 lcPin5 = false := by
  apply lcUAtomSplit lcUn823n1p5
  intro b hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi823n1p5q1
  · exact lcBi823n1p5q2
  · exact lcBi823n1p5q4
  · decide +kernel
  · exact lcBi823n1p5q8
  · exact lcBi823n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p8 : lcUAtom 156 8 1 lcStock823 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n1p9 : lcUAtom 156 8 1 lcStock823 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed823n1 : lcUFast 156 9 1 lcStock823 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt823n1p0
  · exact lcAt823n1p1
  · exact lcAt823n1p2
  · exact lcAt823n1p4
  · exact lcAt823n1p5
  · exact lcAt823n1p8
  · exact lcAt823n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p0 : lcUAtom 156 8 2 lcStock823 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p1 : lcUAtom 156 8 2 lcStock823 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p2 : lcUAtom 156 8 2 lcStock823 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p4 : lcUAtom 156 8 2 lcStock823 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p5 : lcUAtom 156 8 2 lcStock823 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p8 : lcUAtom 156 8 2 lcStock823 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt823n2p9 : lcUAtom 156 8 2 lcStock823 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed823n2 : lcUFast 156 9 2 lcStock823 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock823, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt823n2p0
  · exact lcAt823n2p1
  · exact lcAt823n2p2
  · exact lcAt823n2p4
  · exact lcAt823n2p5
  · exact lcAt823n2p8
  · exact lcAt823n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed823n3 : lcUFast 156 9 3 lcStock823 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n1p0 : lcUUnaryAt 156 8 1 lcStock825 lcPin0 = false := by decide +kernel

def lcBi825n1p0q3c1h1s : List Nat := [(lcPin0 ||| lcPin3), lcPin0, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a0 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a1 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a2 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a3 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a4 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1a5 : lcUAtom 156 7 1 lcBi825n1p0q3c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock825.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 156 8 1 lcBi825n1p0q3c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p0q3c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p0q3c1h1a0
  · exact lcBi825n1p0q3c1h1a1
  · exact lcBi825n1p0q3c1h1a2
  · exact lcBi825n1p0q3c1h1a3
  · exact lcBi825n1p0q3c1h1a4
  · exact lcBi825n1p0q3c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3c1h2 : lcUFast 156 8 1 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock825.erase lcPin0).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q3 : lcUBinaryAt 156 8 1 lcStock825 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p0q3c1h1, lcBi825n1p0q3c1h2]
  decide +kernel

def lcBi825n1p0q4c1h1s : List Nat := [(lcPin0 ||| lcPin4), lcPin0, lcPin3, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a0 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s (lcPin0 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a1 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a2 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a3 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a4 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1a5 : lcUAtom 156 7 1 lcBi825n1p0q4c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin4) :: lcPin0 :: ((lcStock825.erase lcPin0).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p0q4c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p0q4c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p0q4c1h1a0
  · exact lcBi825n1p0q4c1h1a1
  · exact lcBi825n1p0q4c1h1a2
  · exact lcBi825n1p0q4c1h1a3
  · exact lcBi825n1p0q4c1h1a4
  · exact lcBi825n1p0q4c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4c1h2 : lcUFast 156 8 1 ((lcPin0 ||| lcPin4) :: lcPin4 :: ((lcStock825.erase lcPin0).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q4 : lcUBinaryAt 156 8 1 lcStock825 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p0q4c1h1, lcBi825n1p0q4c1h2]
  decide +kernel

def lcBi825n1p0q8c0h3s : List Nat := [(lcPin0 &&& lcPin8), lcPin0, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a0 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s (lcPin0 &&& lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a1 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a2 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a3 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a4 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a5 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3a6 : lcUAtom 156 7 1 lcBi825n1p0q8c0h3s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c0h3 : lcUFast 156 8 1 ((lcPin0 &&& lcPin8) :: lcStock825) = false := by
  change lcUFast 156 8 1 lcBi825n1p0q8c0h3s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p0q8c0h3s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p0q8c0h3a0
  · exact lcBi825n1p0q8c0h3a1
  · exact lcBi825n1p0q8c0h3a2
  · exact lcBi825n1p0q8c0h3a3
  · exact lcBi825n1p0q8c0h3a4
  · exact lcBi825n1p0q8c0h3a5
  · exact lcBi825n1p0q8c0h3a6


def lcBi825n1p0q8c1h3s : List Nat := [(lcPin0 ||| lcPin8), lcPin0, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a0 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s (lcPin0 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a1 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a2 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a3 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a4 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a5 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3a6 : lcUAtom 156 7 1 lcBi825n1p0q8c1h3s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8c1h3 : lcUFast 156 8 1 ((lcPin0 ||| lcPin8) :: lcStock825) = false := by
  change lcUFast 156 8 1 lcBi825n1p0q8c1h3s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p0q8c1h3s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p0q8c1h3a0
  · exact lcBi825n1p0q8c1h3a1
  · exact lcBi825n1p0q8c1h3a2
  · exact lcBi825n1p0q8c1h3a3
  · exact lcBi825n1p0q8c1h3a4
  · exact lcBi825n1p0q8c1h3a5
  · exact lcBi825n1p0q8c1h3a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q8 : lcUBinaryAt 156 8 1 lcStock825 lcPin0 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p0q8c0h3, lcBi825n1p0q8c1h3]
  decide +kernel

def lcBi825n1p0q9c1h1s : List Nat := [(lcPin0 ||| lcPin9), lcPin0, lcPin3, lcPin4, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a0 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s (lcPin0 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a1 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a2 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a3 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a4 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1a5 : lcUAtom 156 7 1 lcBi825n1p0q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9c1h1 : lcUFast 156 8 1 ((lcPin0 ||| lcPin9) :: lcPin0 :: ((lcStock825.erase lcPin0).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p0q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p0q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p0q9c1h1a0
  · exact lcBi825n1p0q9c1h1a1
  · exact lcBi825n1p0q9c1h1a2
  · exact lcBi825n1p0q9c1h1a3
  · exact lcBi825n1p0q9c1h1a4
  · exact lcBi825n1p0q9c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p0q9 : lcUBinaryAt 156 8 1 lcStock825 lcPin0 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p0q9c1h1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p0 : lcUAtom 156 8 1 lcStock825 lcPin0 = false := by
  apply lcUAtomSplit lcUn825n1p0
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi825n1p0q3
  · exact lcBi825n1p0q4
  · decide +kernel
  · exact lcBi825n1p0q8
  · exact lcBi825n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n1p3 : lcUUnaryAt 156 8 1 lcStock825 lcPin3 = false := by decide +kernel

def lcBi825n1p3q4c1h0s : List Nat := [(lcPin3 ||| lcPin4), lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a0 : lcUAtom 156 7 1 lcBi825n1p3q4c1h0s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a1 : lcUAtom 156 7 1 lcBi825n1p3q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2u : lcUUnaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2b0 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin5 (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2b1 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin5 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2b3 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2b4 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a2 : lcUAtom 156 7 1 lcBi825n1p3q4c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi825n1p3q4c1h0a2u
  intro b hmem
  simp only [lcBi825n1p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q4c1h0a2b0
  · exact lcBi825n1p3q4c1h0a2b1
  · decide +kernel
  · exact lcBi825n1p3q4c1h0a2b3
  · exact lcBi825n1p3q4c1h0a2b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a3u : lcUUnaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a3b0 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin8 (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a3b4 : lcUBinaryAt 156 7 1 lcBi825n1p3q4c1h0s lcPin8 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a3 : lcUAtom 156 7 1 lcBi825n1p3q4c1h0s lcPin8 = false := by
  apply lcUAtomSplit lcBi825n1p3q4c1h0a3u
  intro b hmem
  simp only [lcBi825n1p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q4c1h0a3b0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p3q4c1h0a3b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0a4 : lcUAtom 156 7 1 lcBi825n1p3q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h0 : lcUFast 156 8 1 ((lcPin3 ||| lcPin4) :: ((lcStock825.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p3q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q4c1h0a0
  · exact lcBi825n1p3q4c1h0a1
  · exact lcBi825n1p3q4c1h0a2
  · exact lcBi825n1p3q4c1h0a3
  · exact lcBi825n1p3q4c1h0a4


def lcBi825n1p3q4c1h1s : List Nat := [(lcPin3 ||| lcPin4), lcPin3, lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a0 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a1 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a2 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a3 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a4 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1a5 : lcUAtom 156 7 1 lcBi825n1p3q4c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h1 : lcUFast 156 8 1 ((lcPin3 ||| lcPin4) :: lcPin3 :: ((lcStock825.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p3q4c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p3q4c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q4c1h1a0
  · exact lcBi825n1p3q4c1h1a1
  · exact lcBi825n1p3q4c1h1a2
  · exact lcBi825n1p3q4c1h1a3
  · exact lcBi825n1p3q4c1h1a4
  · exact lcBi825n1p3q4c1h1a5


def lcBi825n1p3q4c1h2s : List Nat := [(lcPin3 ||| lcPin4), lcPin4, lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a0 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a1 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a2 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a3 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a4 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2a5 : lcUAtom 156 7 1 lcBi825n1p3q4c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h2 : lcUFast 156 8 1 ((lcPin3 ||| lcPin4) :: lcPin4 :: ((lcStock825.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p3q4c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p3q4c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q4c1h2a0
  · exact lcBi825n1p3q4c1h2a1
  · exact lcBi825n1p3q4c1h2a2
  · exact lcBi825n1p3q4c1h2a3
  · exact lcBi825n1p3q4c1h2a4
  · exact lcBi825n1p3q4c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4c1h3 : lcUFast 156 8 1 ((lcPin3 ||| lcPin4) :: lcStock825) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q4 : lcUBinaryAt 156 8 1 lcStock825 lcPin3 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p3q4c1h0, lcBi825n1p3q4c1h1, lcBi825n1p3q4c1h2, lcBi825n1p3q4c1h3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q8 : lcUBinaryAt 156 8 1 lcStock825 lcPin3 lcPin8 = false := by decide +kernel

def lcBi825n1p3q9c1h2s : List Nat := [(lcPin3 ||| lcPin9), lcPin9, lcPin0, lcPin4, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a0 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s (lcPin3 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a1 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a2 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a3 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a4 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2a5 : lcUAtom 156 7 1 lcBi825n1p3q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h2 : lcUFast 156 8 1 ((lcPin3 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin3).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p3q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p3q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p3q9c1h2a0
  · exact lcBi825n1p3q9c1h2a1
  · exact lcBi825n1p3q9c1h2a2
  · exact lcBi825n1p3q9c1h2a3
  · exact lcBi825n1p3q9c1h2a4
  · exact lcBi825n1p3q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9c1h3 : lcUFast 156 8 1 ((lcPin3 ||| lcPin9) :: lcStock825) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p3q9 : lcUBinaryAt 156 8 1 lcStock825 lcPin3 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p3q9c1h2, lcBi825n1p3q9c1h3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p3 : lcUAtom 156 8 1 lcStock825 lcPin3 = false := by
  apply lcUAtomSplit lcUn825n1p3
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p3q4
  · decide +kernel
  · exact lcBi825n1p3q8
  · exact lcBi825n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p4 : lcUAtom 156 8 1 lcStock825 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n1p5 : lcUUnaryAt 156 8 1 lcStock825 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q0 : lcUBinaryAt 156 8 1 lcStock825 lcPin5 lcPin0 = false := by decide +kernel

def lcBi825n1p5q3c1h0s : List Nat := [(lcPin5 ||| lcPin3), lcPin0, lcPin4, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a0u : lcUUnaryAt 156 7 1 lcBi825n1p5q3c1h0s (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a0b2 : lcUBinaryAt 156 7 1 lcBi825n1p5q3c1h0s (lcPin5 ||| lcPin3) lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a0b3 : lcUBinaryAt 156 7 1 lcBi825n1p5q3c1h0s (lcPin5 ||| lcPin3) lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a0b4 : lcUBinaryAt 156 7 1 lcBi825n1p5q3c1h0s (lcPin5 ||| lcPin3) lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a0 : lcUAtom 156 7 1 lcBi825n1p5q3c1h0s (lcPin5 ||| lcPin3) = false := by
  apply lcUAtomSplit lcBi825n1p5q3c1h0a0u
  intro b hmem
  simp only [lcBi825n1p5q3c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p5q3c1h0a0b2
  · exact lcBi825n1p5q3c1h0a0b3
  · exact lcBi825n1p5q3c1h0a0b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a1 : lcUAtom 156 7 1 lcBi825n1p5q3c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a2 : lcUAtom 156 7 1 lcBi825n1p5q3c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a3 : lcUAtom 156 7 1 lcBi825n1p5q3c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0a4 : lcUAtom 156 7 1 lcBi825n1p5q3c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h0 : lcUFast 156 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock825.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q3c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q3c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q3c1h0a0
  · exact lcBi825n1p5q3c1h0a1
  · exact lcBi825n1p5q3c1h0a2
  · exact lcBi825n1p5q3c1h0a3
  · exact lcBi825n1p5q3c1h0a4


def lcBi825n1p5q3c1h2s : List Nat := [(lcPin5 ||| lcPin3), lcPin3, lcPin0, lcPin4, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a0 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a1 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a2 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a3 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a4 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2a5 : lcUAtom 156 7 1 lcBi825n1p5q3c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock825.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q3c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q3c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q3c1h2a0
  · exact lcBi825n1p5q3c1h2a1
  · exact lcBi825n1p5q3c1h2a2
  · exact lcBi825n1p5q3c1h2a3
  · exact lcBi825n1p5q3c1h2a4
  · exact lcBi825n1p5q3c1h2a5


def lcBi825n1p5q3c1h1s : List Nat := [(lcPin5 ||| lcPin3), lcPin5, lcPin0, lcPin4, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a0 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a1 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a2 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a3 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a4 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1a5 : lcUAtom 156 7 1 lcBi825n1p5q3c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin3) :: lcPin5 :: ((lcStock825.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q3c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q3c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q3c1h1a0
  · exact lcBi825n1p5q3c1h1a1
  · exact lcBi825n1p5q3c1h1a2
  · exact lcBi825n1p5q3c1h1a3
  · exact lcBi825n1p5q3c1h1a4
  · exact lcBi825n1p5q3c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q3 : lcUBinaryAt 156 8 1 lcStock825 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p5q3c1h0, lcBi825n1p5q3c1h2, lcBi825n1p5q3c1h1]
  decide +kernel

def lcBi825n1p5q4c1h0s : List Nat := [(lcPin5 ||| lcPin4), lcPin0, lcPin3, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a0 : lcUAtom 156 7 1 lcBi825n1p5q4c1h0s (lcPin5 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a1 : lcUAtom 156 7 1 lcBi825n1p5q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a2u : lcUUnaryAt 156 7 1 lcBi825n1p5q4c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a2b0 : lcUBinaryAt 156 7 1 lcBi825n1p5q4c1h0s lcPin3 (lcPin5 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a2b3 : lcUBinaryAt 156 7 1 lcBi825n1p5q4c1h0s lcPin3 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a2b4 : lcUBinaryAt 156 7 1 lcBi825n1p5q4c1h0s lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a2 : lcUAtom 156 7 1 lcBi825n1p5q4c1h0s lcPin3 = false := by
  apply lcUAtomSplit lcBi825n1p5q4c1h0a2u
  intro b hmem
  simp only [lcBi825n1p5q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q4c1h0a2b0
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p5q4c1h0a2b3
  · exact lcBi825n1p5q4c1h0a2b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a3 : lcUAtom 156 7 1 lcBi825n1p5q4c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0a4 : lcUAtom 156 7 1 lcBi825n1p5q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h0 : lcUFast 156 8 1 ((lcPin5 ||| lcPin4) :: ((lcStock825.erase lcPin5).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q4c1h0a0
  · exact lcBi825n1p5q4c1h0a1
  · exact lcBi825n1p5q4c1h0a2
  · exact lcBi825n1p5q4c1h0a3
  · exact lcBi825n1p5q4c1h0a4


def lcBi825n1p5q4c1h1s : List Nat := [(lcPin5 ||| lcPin4), lcPin5, lcPin0, lcPin3, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a0 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s (lcPin5 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a1 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a2 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a3 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a4 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1a5 : lcUAtom 156 7 1 lcBi825n1p5q4c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin4) :: lcPin5 :: ((lcStock825.erase lcPin5).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q4c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q4c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q4c1h1a0
  · exact lcBi825n1p5q4c1h1a1
  · exact lcBi825n1p5q4c1h1a2
  · exact lcBi825n1p5q4c1h1a3
  · exact lcBi825n1p5q4c1h1a4
  · exact lcBi825n1p5q4c1h1a5


def lcBi825n1p5q4c1h2s : List Nat := [(lcPin5 ||| lcPin4), lcPin4, lcPin0, lcPin3, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a0 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s (lcPin5 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a1 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a2 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a3 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a4 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2a5 : lcUAtom 156 7 1 lcBi825n1p5q4c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin4) :: lcPin4 :: ((lcStock825.erase lcPin5).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q4c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q4c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q4c1h2a0
  · exact lcBi825n1p5q4c1h2a1
  · exact lcBi825n1p5q4c1h2a2
  · exact lcBi825n1p5q4c1h2a3
  · exact lcBi825n1p5q4c1h2a4
  · exact lcBi825n1p5q4c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q4 : lcUBinaryAt 156 8 1 lcStock825 lcPin5 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p5q4c1h0, lcBi825n1p5q4c1h1, lcBi825n1p5q4c1h2]
  decide +kernel

def lcBi825n1p5q8c1h1s : List Nat := [(lcPin5 ||| lcPin8), lcPin5, lcPin0, lcPin3, lcPin4, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a0 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a1 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a2 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a3 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a4 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1a5 : lcUAtom 156 7 1 lcBi825n1p5q8c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin5 :: ((lcStock825.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q8c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q8c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q8c1h1a0
  · exact lcBi825n1p5q8c1h1a1
  · exact lcBi825n1p5q8c1h1a2
  · exact lcBi825n1p5q8c1h1a3
  · exact lcBi825n1p5q8c1h1a4
  · exact lcBi825n1p5q8c1h1a5


def lcBi825n1p5q8c1h2s : List Nat := [(lcPin5 ||| lcPin8), lcPin8, lcPin0, lcPin3, lcPin4, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a0 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s (lcPin5 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a1 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a2 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a3 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a4 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2a5 : lcUAtom 156 7 1 lcBi825n1p5q8c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin8) :: lcPin8 :: ((lcStock825.erase lcPin5).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q8c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q8c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q8c1h2a0
  · exact lcBi825n1p5q8c1h2a1
  · exact lcBi825n1p5q8c1h2a2
  · exact lcBi825n1p5q8c1h2a3
  · exact lcBi825n1p5q8c1h2a4
  · exact lcBi825n1p5q8c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q8 : lcUBinaryAt 156 8 1 lcStock825 lcPin5 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p5q8c1h1, lcBi825n1p5q8c1h2]
  decide +kernel

def lcBi825n1p5q9c1h1s : List Nat := [(lcPin5 ||| lcPin9), lcPin5, lcPin0, lcPin3, lcPin4, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a0 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a1 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a2 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a3 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a4 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1a5 : lcUAtom 156 7 1 lcBi825n1p5q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h1 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcPin5 :: ((lcStock825.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q9c1h1a0
  · exact lcBi825n1p5q9c1h1a1
  · exact lcBi825n1p5q9c1h1a2
  · exact lcBi825n1p5q9c1h1a3
  · exact lcBi825n1p5q9c1h1a4
  · exact lcBi825n1p5q9c1h1a5


def lcBi825n1p5q9c1h2s : List Nat := [(lcPin5 ||| lcPin9), lcPin9, lcPin0, lcPin3, lcPin4, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a0 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a1 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a2 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a3 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a4 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2a5 : lcUAtom 156 7 1 lcBi825n1p5q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h2 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q9c1h2a0
  · exact lcBi825n1p5q9c1h2a1
  · exact lcBi825n1p5q9c1h2a2
  · exact lcBi825n1p5q9c1h2a3
  · exact lcBi825n1p5q9c1h2a4
  · exact lcBi825n1p5q9c1h2a5


def lcBi825n1p5q9c1h3s : List Nat := [(lcPin5 ||| lcPin9), lcPin0, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a0 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a1 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a2 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a3 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a4 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a5 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3a6 : lcUAtom 156 7 1 lcBi825n1p5q9c1h3s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9c1h3 : lcUFast 156 8 1 ((lcPin5 ||| lcPin9) :: lcStock825) = false := by
  change lcUFast 156 8 1 lcBi825n1p5q9c1h3s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p5q9c1h3s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q9c1h3a0
  · exact lcBi825n1p5q9c1h3a1
  · exact lcBi825n1p5q9c1h3a2
  · exact lcBi825n1p5q9c1h3a3
  · exact lcBi825n1p5q9c1h3a4
  · exact lcBi825n1p5q9c1h3a5
  · exact lcBi825n1p5q9c1h3a6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p5q9 : lcUBinaryAt 156 8 1 lcStock825 lcPin5 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p5q9c1h1, lcBi825n1p5q9c1h2, lcBi825n1p5q9c1h3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p5 : lcUAtom 156 8 1 lcStock825 lcPin5 = false := by
  apply lcUAtomSplit lcUn825n1p5
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p5q0
  · exact lcBi825n1p5q3
  · exact lcBi825n1p5q4
  · decide +kernel
  · exact lcBi825n1p5q8
  · exact lcBi825n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n1p8 : lcUUnaryAt 156 8 1 lcStock825 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q4 : lcUBinaryAt 156 8 1 lcStock825 lcPin8 lcPin4 = false := by decide +kernel

def lcBi825n1p8q9c1h1s : List Nat := [(lcPin8 ||| lcPin9), lcPin8, lcPin0, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a0 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a1 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a2 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a3 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a4 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1a5 : lcUAtom 156 7 1 lcBi825n1p8q9c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h1 : lcUFast 156 8 1 ((lcPin8 ||| lcPin9) :: lcPin8 :: ((lcStock825.erase lcPin8).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p8q9c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p8q9c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p8q9c1h1a0
  · exact lcBi825n1p8q9c1h1a1
  · exact lcBi825n1p8q9c1h1a2
  · exact lcBi825n1p8q9c1h1a3
  · exact lcBi825n1p8q9c1h1a4
  · exact lcBi825n1p8q9c1h1a5


def lcBi825n1p8q9c1h2s : List Nat := [(lcPin8 ||| lcPin9), lcPin9, lcPin0, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a0 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a1 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a2 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a3u : lcUUnaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a3b1 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a3b4 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a3 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s lcPin3 = false := by
  apply lcUAtomSplit lcBi825n1p8q9c1h2a3u
  intro b hmem
  simp only [lcBi825n1p8q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi825n1p8q9c1h2a3b1
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p8q9c1h2a3b4
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a4 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5u : lcUUnaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5b0 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin5 (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5b1 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5b3 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5b4 : lcUBinaryAt 156 7 1 lcBi825n1p8q9c1h2s lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2a5 : lcUAtom 156 7 1 lcBi825n1p8q9c1h2s lcPin5 = false := by
  apply lcUAtomSplit lcBi825n1p8q9c1h2a5u
  intro b hmem
  simp only [lcBi825n1p8q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p8q9c1h2a5b0
  · exact lcBi825n1p8q9c1h2a5b1
  · decide +kernel
  · exact lcBi825n1p8q9c1h2a5b3
  · exact lcBi825n1p8q9c1h2a5b4
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9c1h2 : lcUFast 156 8 1 ((lcPin8 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin8).erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcBi825n1p8q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p8q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p8q9c1h2a0
  · exact lcBi825n1p8q9c1h2a1
  · exact lcBi825n1p8q9c1h2a2
  · exact lcBi825n1p8q9c1h2a3
  · exact lcBi825n1p8q9c1h2a4
  · exact lcBi825n1p8q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p8q9 : lcUBinaryAt 156 8 1 lcStock825 lcPin8 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p8q9c1h1, lcBi825n1p8q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p8 : lcUAtom 156 8 1 lcStock825 lcPin8 = false := by
  apply lcUAtomSplit lcUn825n1p8
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p8q4
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p8q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n1p9 : lcUUnaryAt 156 8 1 lcStock825 lcPin9 = false := by decide +kernel

def lcBi825n1p9q4c1h1s : List Nat := [(lcPin9 ||| lcPin4), lcPin9, lcPin0, lcPin3, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a0 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s (lcPin9 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a1 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a2 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a3 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a4 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1a5 : lcUAtom 156 7 1 lcBi825n1p9q4c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h1 : lcUFast 156 8 1 ((lcPin9 ||| lcPin4) :: lcPin9 :: ((lcStock825.erase lcPin9).erase lcPin4)) = false := by
  change lcUFast 156 8 1 lcBi825n1p9q4c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n1p9q4c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n1p9q4c1h1a0
  · exact lcBi825n1p9q4c1h1a1
  · exact lcBi825n1p9q4c1h1a2
  · exact lcBi825n1p9q4c1h1a3
  · exact lcBi825n1p9q4c1h1a4
  · exact lcBi825n1p9q4c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4c1h3 : lcUFast 156 8 1 ((lcPin9 ||| lcPin4) :: lcStock825) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n1p9q4 : lcUBinaryAt 156 8 1 lcStock825 lcPin9 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n1p9q4c1h1, lcBi825n1p9q4c1h3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n1p9 : lcUAtom 156 8 1 lcStock825 lcPin9 = false := by
  apply lcUAtomSplit lcUn825n1p9
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n1p9q4
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed825n1 : lcUFast 156 9 1 lcStock825 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt825n1p0
  · exact lcAt825n1p3
  · exact lcAt825n1p4
  · exact lcAt825n1p5
  · exact lcAt825n1p8
  · exact lcAt825n1p9


def lcUn825n2p0c2h0s : List Nat := [(lcPin0 ^^^ lcMask 156), lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a0 : lcUAtom 156 7 1 lcUn825n2p0c2h0s (lcPin0 ^^^ lcMask 156) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a1 : lcUAtom 156 7 1 lcUn825n2p0c2h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a2 : lcUAtom 156 7 1 lcUn825n2p0c2h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a3 : lcUAtom 156 7 1 lcUn825n2p0c2h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a4 : lcUAtom 156 7 1 lcUn825n2p0c2h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0a5 : lcUAtom 156 7 1 lcUn825n2p0c2h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0c2h0 : lcUFast 156 8 1 ((lcPin0 ^^^ lcMask 156) :: (lcStock825.erase lcPin0)) = false := by
  change lcUFast 156 8 1 lcUn825n2p0c2h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcUn825n2p0c2h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcUn825n2p0c2h0a0
  · exact lcUn825n2p0c2h0a1
  · exact lcUn825n2p0c2h0a2
  · exact lcUn825n2p0c2h0a3
  · exact lcUn825n2p0c2h0a4
  · exact lcUn825n2p0c2h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p0 : lcUUnaryAt 156 8 2 lcStock825 lcPin0 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcUn825n2p0c2h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p0q3 : lcUBinaryAt 156 8 2 lcStock825 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p0q4 : lcUBinaryAt 156 8 2 lcStock825 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p0q9 : lcUBinaryAt 156 8 2 lcStock825 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p0 : lcUAtom 156 8 2 lcStock825 lcPin0 = false := by
  apply lcUAtomSplit lcUn825n2p0
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi825n2p0q3
  · exact lcBi825n2p0q4
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p3 : lcUUnaryAt 156 8 2 lcStock825 lcPin3 = false := by decide +kernel

def lcBi825n2p3q4c1h0s : List Nat := [(lcPin3 ||| lcPin4), lcPin0, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a0 : lcUAtom 156 7 2 lcBi825n2p3q4c1h0s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a1 : lcUAtom 156 7 2 lcBi825n2p3q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a2u : lcUUnaryAt 156 7 2 lcBi825n2p3q4c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a2b0 : lcUBinaryAt 156 7 2 lcBi825n2p3q4c1h0s lcPin5 (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a2b3 : lcUBinaryAt 156 7 2 lcBi825n2p3q4c1h0s lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a2b4 : lcUBinaryAt 156 7 2 lcBi825n2p3q4c1h0s lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a2 : lcUAtom 156 7 2 lcBi825n2p3q4c1h0s lcPin5 = false := by
  apply lcUAtomSplit lcBi825n2p3q4c1h0a2u
  intro b hmem
  simp only [lcBi825n2p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p3q4c1h0a2b0
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p3q4c1h0a2b3
  · exact lcBi825n2p3q4c1h0a2b4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a3 : lcUAtom 156 7 2 lcBi825n2p3q4c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0a4 : lcUAtom 156 7 2 lcBi825n2p3q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4c1h0 : lcUFast 156 8 2 ((lcPin3 ||| lcPin4) :: ((lcStock825.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 2 lcBi825n2p3q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p3q4c1h0a0
  · exact lcBi825n2p3q4c1h0a1
  · exact lcBi825n2p3q4c1h0a2
  · exact lcBi825n2p3q4c1h0a3
  · exact lcBi825n2p3q4c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q4 : lcUBinaryAt 156 8 2 lcStock825 lcPin3 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p3q4c1h0]
  decide +kernel

def lcBi825n2p3q9c1h2s : List Nat := [(lcPin3 ||| lcPin9), lcPin9, lcPin0, lcPin4, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a0 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s (lcPin3 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a1 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a2 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a3 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a4 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2a5 : lcUAtom 156 7 2 lcBi825n2p3q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9c1h2 : lcUFast 156 8 2 ((lcPin3 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin3).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi825n2p3q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p3q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p3q9c1h2a0
  · exact lcBi825n2p3q9c1h2a1
  · exact lcBi825n2p3q9c1h2a2
  · exact lcBi825n2p3q9c1h2a3
  · exact lcBi825n2p3q9c1h2a4
  · exact lcBi825n2p3q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p3q9 : lcUBinaryAt 156 8 2 lcStock825 lcPin3 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p3q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p3 : lcUAtom 156 8 2 lcStock825 lcPin3 = false := by
  apply lcUAtomSplit lcUn825n2p3
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p3q4
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p4 : lcUAtom 156 8 2 lcStock825 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p5 : lcUUnaryAt 156 8 2 lcStock825 lcPin5 = false := by decide +kernel

def lcBi825n2p5q3c1h0s : List Nat := [(lcPin5 ||| lcPin3), lcPin0, lcPin4, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0a0 : lcUAtom 156 7 2 lcBi825n2p5q3c1h0s (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0a1 : lcUAtom 156 7 2 lcBi825n2p5q3c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0a2 : lcUAtom 156 7 2 lcBi825n2p5q3c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0a3 : lcUAtom 156 7 2 lcBi825n2p5q3c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0a4 : lcUAtom 156 7 2 lcBi825n2p5q3c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3c1h0 : lcUFast 156 8 2 ((lcPin5 ||| lcPin3) :: ((lcStock825.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 156 8 2 lcBi825n2p5q3c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p5q3c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p5q3c1h0a0
  · exact lcBi825n2p5q3c1h0a1
  · exact lcBi825n2p5q3c1h0a2
  · exact lcBi825n2p5q3c1h0a3
  · exact lcBi825n2p5q3c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q3 : lcUBinaryAt 156 8 2 lcStock825 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p5q3c1h0]
  decide +kernel

def lcBi825n2p5q4c1h0s : List Nat := [(lcPin5 ||| lcPin4), lcPin0, lcPin3, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0a0 : lcUAtom 156 7 2 lcBi825n2p5q4c1h0s (lcPin5 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0a1 : lcUAtom 156 7 2 lcBi825n2p5q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0a2 : lcUAtom 156 7 2 lcBi825n2p5q4c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0a3 : lcUAtom 156 7 2 lcBi825n2p5q4c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0a4 : lcUAtom 156 7 2 lcBi825n2p5q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4c1h0 : lcUFast 156 8 2 ((lcPin5 ||| lcPin4) :: ((lcStock825.erase lcPin5).erase lcPin4)) = false := by
  change lcUFast 156 8 2 lcBi825n2p5q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p5q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p5q4c1h0a0
  · exact lcBi825n2p5q4c1h0a1
  · exact lcBi825n2p5q4c1h0a2
  · exact lcBi825n2p5q4c1h0a3
  · exact lcBi825n2p5q4c1h0a4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q4 : lcUBinaryAt 156 8 2 lcStock825 lcPin5 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p5q4c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q8 : lcUBinaryAt 156 8 2 lcStock825 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h1 : lcUFast 156 8 2 ((lcPin5 ||| lcPin9) :: lcPin5 :: ((lcStock825.erase lcPin5).erase lcPin9)) = false := by decide +kernel

def lcBi825n2p5q9c1h2s : List Nat := [(lcPin5 ||| lcPin9), lcPin9, lcPin0, lcPin3, lcPin4, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a0 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s (lcPin5 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a1 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a2 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a3 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a4 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2a5 : lcUAtom 156 7 2 lcBi825n2p5q9c1h2s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9c1h2 : lcUFast 156 8 2 ((lcPin5 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin5).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi825n2p5q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p5q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p5q9c1h2a0
  · exact lcBi825n2p5q9c1h2a1
  · exact lcBi825n2p5q9c1h2a2
  · exact lcBi825n2p5q9c1h2a3
  · exact lcBi825n2p5q9c1h2a4
  · exact lcBi825n2p5q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p5q9 : lcUBinaryAt 156 8 2 lcStock825 lcPin5 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p5q9c1h1, lcBi825n2p5q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p5 : lcUAtom 156 8 2 lcStock825 lcPin5 = false := by
  apply lcUAtomSplit lcUn825n2p5
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi825n2p5q3
  · exact lcBi825n2p5q4
  · decide +kernel
  · exact lcBi825n2p5q8
  · exact lcBi825n2p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p8 : lcUUnaryAt 156 8 2 lcStock825 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h1 : lcUFast 156 8 2 ((lcPin8 ||| lcPin9) :: lcPin8 :: ((lcStock825.erase lcPin8).erase lcPin9)) = false := by decide +kernel

def lcBi825n2p8q9c1h2s : List Nat := [(lcPin8 ||| lcPin9), lcPin9, lcPin0, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a0 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s (lcPin8 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a1 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a2 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a3 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a4 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2a5 : lcUAtom 156 7 2 lcBi825n2p8q9c1h2s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9c1h2 : lcUFast 156 8 2 ((lcPin8 ||| lcPin9) :: lcPin9 :: ((lcStock825.erase lcPin8).erase lcPin9)) = false := by
  change lcUFast 156 8 2 lcBi825n2p8q9c1h2s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p8q9c1h2s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p8q9c1h2a0
  · exact lcBi825n2p8q9c1h2a1
  · exact lcBi825n2p8q9c1h2a2
  · exact lcBi825n2p8q9c1h2a3
  · exact lcBi825n2p8q9c1h2a4
  · exact lcBi825n2p8q9c1h2a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p8q9 : lcUBinaryAt 156 8 2 lcStock825 lcPin8 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p8q9c1h1, lcBi825n2p8q9c1h2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p8 : lcUAtom 156 8 2 lcStock825 lcPin8 = false := by
  apply lcUAtomSplit lcUn825n2p8
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p8q9


def lcUn825n2p9c2h0s : List Nat := [(lcPin9 ^^^ lcMask 156), lcPin0, lcPin3, lcPin4, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a0 : lcUAtom 156 7 1 lcUn825n2p9c2h0s (lcPin9 ^^^ lcMask 156) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a1 : lcUAtom 156 7 1 lcUn825n2p9c2h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a2 : lcUAtom 156 7 1 lcUn825n2p9c2h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a3 : lcUAtom 156 7 1 lcUn825n2p9c2h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a4 : lcUAtom 156 7 1 lcUn825n2p9c2h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0a5 : lcUAtom 156 7 1 lcUn825n2p9c2h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h0 : lcUFast 156 8 1 ((lcPin9 ^^^ lcMask 156) :: (lcStock825.erase lcPin9)) = false := by
  change lcUFast 156 8 1 lcUn825n2p9c2h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcUn825n2p9c2h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcUn825n2p9c2h0a0
  · exact lcUn825n2p9c2h0a1
  · exact lcUn825n2p9c2h0a2
  · exact lcUn825n2p9c2h0a3
  · exact lcUn825n2p9c2h0a4
  · exact lcUn825n2p9c2h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9c2h1 : lcUFast 156 8 1 ((lcPin9 ^^^ lcMask 156) :: lcStock825) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n2p9 : lcUUnaryAt 156 8 2 lcStock825 lcPin9 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcUn825n2p9c2h0, lcUn825n2p9c2h1]
  decide +kernel

def lcBi825n2p9q4c1h1s : List Nat := [(lcPin9 ||| lcPin4), lcPin9, lcPin0, lcPin3, lcPin5, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a0 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s (lcPin9 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a1 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a2 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a3 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a4 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1a5 : lcUAtom 156 7 2 lcBi825n2p9q4c1h1s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4c1h1 : lcUFast 156 8 2 ((lcPin9 ||| lcPin4) :: lcPin9 :: ((lcStock825.erase lcPin9).erase lcPin4)) = false := by
  change lcUFast 156 8 2 lcBi825n2p9q4c1h1s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi825n2p9q4c1h1s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi825n2p9q4c1h1a0
  · exact lcBi825n2p9q4c1h1a1
  · exact lcBi825n2p9q4c1h1a2
  · exact lcBi825n2p9q4c1h1a3
  · exact lcBi825n2p9q4c1h1a4
  · exact lcBi825n2p9q4c1h1a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n2p9q4 : lcUBinaryAt 156 8 2 lcStock825 lcPin9 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi825n2p9q4c1h1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n2p9 : lcUAtom 156 8 2 lcStock825 lcPin9 = false := by
  apply lcUAtomSplit lcUn825n2p9
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n2p9q4
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed825n2 : lcUFast 156 9 2 lcStock825 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt825n2p0
  · exact lcAt825n2p3
  · exact lcAt825n2p4
  · exact lcAt825n2p5
  · exact lcAt825n2p8
  · exact lcAt825n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p0 : lcUAtom 156 8 3 lcStock825 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n3p3 : lcUUnaryAt 156 8 3 lcStock825 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n3p3q4 : lcUBinaryAt 156 8 3 lcStock825 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p3 : lcUAtom 156 8 3 lcStock825 lcPin3 = false := by
  apply lcUAtomSplit lcUn825n3p3
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi825n3p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p4 : lcUAtom 156 8 3 lcStock825 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn825n3p5 : lcUUnaryAt 156 8 3 lcStock825 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n3p5q3 : lcUBinaryAt 156 8 3 lcStock825 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi825n3p5q4 : lcUBinaryAt 156 8 3 lcStock825 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p5 : lcUAtom 156 8 3 lcStock825 lcPin5 = false := by
  apply lcUAtomSplit lcUn825n3p5
  intro b hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi825n3p5q3
  · exact lcBi825n3p5q4
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p8 : lcUAtom 156 8 3 lcStock825 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt825n3p9 : lcUAtom 156 8 3 lcStock825 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed825n3 : lcUFast 156 9 3 lcStock825 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock825, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt825n3p0
  · exact lcAt825n3p3
  · exact lcAt825n3p4
  · exact lcAt825n3p5
  · exact lcAt825n3p8
  · exact lcAt825n3p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed825n4 : lcUFast 156 9 4 lcStock825 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p0 : lcUAtom 156 8 1 lcStock827 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn827n1p1 : lcUUnaryAt 156 8 1 lcStock827 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p1q3 : lcUBinaryAt 156 8 1 lcStock827 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p1q4 : lcUBinaryAt 156 8 1 lcStock827 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p1q8 : lcUBinaryAt 156 8 1 lcStock827 lcPin1 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p1q9 : lcUBinaryAt 156 8 1 lcStock827 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p1 : lcUAtom 156 8 1 lcStock827 lcPin1 = false := by
  apply lcUAtomSplit lcUn827n1p1
  intro b hmem
  simp only [lcStock827, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi827n1p1q3
  · exact lcBi827n1p1q4
  · decide +kernel
  · exact lcBi827n1p1q8
  · exact lcBi827n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn827n1p3 : lcUUnaryAt 156 8 1 lcStock827 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p3q4 : lcUBinaryAt 156 8 1 lcStock827 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p3q9 : lcUBinaryAt 156 8 1 lcStock827 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p3 : lcUAtom 156 8 1 lcStock827 lcPin3 = false := by
  apply lcUAtomSplit lcUn827n1p3
  intro b hmem
  simp only [lcStock827, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi827n1p3q4
  · decide +kernel
  · decide +kernel
  · exact lcBi827n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p4 : lcUAtom 156 8 1 lcStock827 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn827n1p5 : lcUUnaryAt 156 8 1 lcStock827 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p5q1 : lcUBinaryAt 156 8 1 lcStock827 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p5q3 : lcUBinaryAt 156 8 1 lcStock827 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p5q4 : lcUBinaryAt 156 8 1 lcStock827 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p5q8 : lcUBinaryAt 156 8 1 lcStock827 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi827n1p5q9 : lcUBinaryAt 156 8 1 lcStock827 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p5 : lcUAtom 156 8 1 lcStock827 lcPin5 = false := by
  apply lcUAtomSplit lcUn827n1p5
  intro b hmem
  simp only [lcStock827, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi827n1p5q1
  · exact lcBi827n1p5q3
  · exact lcBi827n1p5q4
  · decide +kernel
  · exact lcBi827n1p5q8
  · exact lcBi827n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p8 : lcUAtom 156 8 1 lcStock827 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n1p9 : lcUAtom 156 8 1 lcStock827 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed827n1 : lcUFast 156 9 1 lcStock827 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock827, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt827n1p0
  · exact lcAt827n1p1
  · exact lcAt827n1p3
  · exact lcAt827n1p4
  · exact lcAt827n1p5
  · exact lcAt827n1p8
  · exact lcAt827n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p0 : lcUAtom 156 8 2 lcStock827 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p1 : lcUAtom 156 8 2 lcStock827 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p3 : lcUAtom 156 8 2 lcStock827 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p4 : lcUAtom 156 8 2 lcStock827 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p5 : lcUAtom 156 8 2 lcStock827 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p8 : lcUAtom 156 8 2 lcStock827 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt827n2p9 : lcUAtom 156 8 2 lcStock827 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed827n2 : lcUFast 156 9 2 lcStock827 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock827, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt827n2p0
  · exact lcAt827n2p1
  · exact lcAt827n2p3
  · exact lcAt827n2p4
  · exact lcAt827n2p5
  · exact lcAt827n2p8
  · exact lcAt827n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed827n3 : lcUFast 156 9 3 lcStock827 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p0 : lcUAtom 156 8 1 lcStock829 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn829n1p2 : lcUUnaryAt 156 8 1 lcStock829 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p2q3 : lcUBinaryAt 156 8 1 lcStock829 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p2q4 : lcUBinaryAt 156 8 1 lcStock829 lcPin2 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p2q8 : lcUBinaryAt 156 8 1 lcStock829 lcPin2 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p2q9 : lcUBinaryAt 156 8 1 lcStock829 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p2 : lcUAtom 156 8 1 lcStock829 lcPin2 = false := by
  apply lcUAtomSplit lcUn829n1p2
  intro b hmem
  simp only [lcStock829, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi829n1p2q3
  · exact lcBi829n1p2q4
  · decide +kernel
  · exact lcBi829n1p2q8
  · exact lcBi829n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn829n1p3 : lcUUnaryAt 156 8 1 lcStock829 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p3q4 : lcUBinaryAt 156 8 1 lcStock829 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p3q9 : lcUBinaryAt 156 8 1 lcStock829 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p3 : lcUAtom 156 8 1 lcStock829 lcPin3 = false := by
  apply lcUAtomSplit lcUn829n1p3
  intro b hmem
  simp only [lcStock829, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi829n1p3q4
  · decide +kernel
  · decide +kernel
  · exact lcBi829n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p4 : lcUAtom 156 8 1 lcStock829 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn829n1p5 : lcUUnaryAt 156 8 1 lcStock829 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p5q2 : lcUBinaryAt 156 8 1 lcStock829 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p5q3 : lcUBinaryAt 156 8 1 lcStock829 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p5q4 : lcUBinaryAt 156 8 1 lcStock829 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p5q8 : lcUBinaryAt 156 8 1 lcStock829 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi829n1p5q9 : lcUBinaryAt 156 8 1 lcStock829 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p5 : lcUAtom 156 8 1 lcStock829 lcPin5 = false := by
  apply lcUAtomSplit lcUn829n1p5
  intro b hmem
  simp only [lcStock829, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi829n1p5q2
  · exact lcBi829n1p5q3
  · exact lcBi829n1p5q4
  · decide +kernel
  · exact lcBi829n1p5q8
  · exact lcBi829n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p8 : lcUAtom 156 8 1 lcStock829 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n1p9 : lcUAtom 156 8 1 lcStock829 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed829n1 : lcUFast 156 9 1 lcStock829 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock829, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt829n1p0
  · exact lcAt829n1p2
  · exact lcAt829n1p3
  · exact lcAt829n1p4
  · exact lcAt829n1p5
  · exact lcAt829n1p8
  · exact lcAt829n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p0 : lcUAtom 156 8 2 lcStock829 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p2 : lcUAtom 156 8 2 lcStock829 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p3 : lcUAtom 156 8 2 lcStock829 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p4 : lcUAtom 156 8 2 lcStock829 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p5 : lcUAtom 156 8 2 lcStock829 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p8 : lcUAtom 156 8 2 lcStock829 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt829n2p9 : lcUAtom 156 8 2 lcStock829 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed829n2 : lcUFast 156 9 2 lcStock829 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock829, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt829n2p0
  · exact lcAt829n2p2
  · exact lcAt829n2p3
  · exact lcAt829n2p4
  · exact lcAt829n2p5
  · exact lcAt829n2p8
  · exact lcAt829n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed829n3 : lcUFast 156 9 3 lcStock829 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn830n1p1 : lcUUnaryAt 156 8 1 lcStock830 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p1q2 : lcUBinaryAt 156 8 1 lcStock830 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p1q3 : lcUBinaryAt 156 8 1 lcStock830 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p1q4 : lcUBinaryAt 156 8 1 lcStock830 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p1q9 : lcUBinaryAt 156 8 1 lcStock830 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p1 : lcUAtom 156 8 1 lcStock830 lcPin1 = false := by
  apply lcUAtomSplit lcUn830n1p1
  intro b hmem
  simp only [lcStock830, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi830n1p1q2
  · exact lcBi830n1p1q3
  · exact lcBi830n1p1q4
  · decide +kernel
  · decide +kernel
  · exact lcBi830n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p2 : lcUAtom 156 8 1 lcStock830 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn830n1p3 : lcUUnaryAt 156 8 1 lcStock830 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p3q4 : lcUBinaryAt 156 8 1 lcStock830 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p3q8 : lcUBinaryAt 156 8 1 lcStock830 lcPin3 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p3 : lcUAtom 156 8 1 lcStock830 lcPin3 = false := by
  apply lcUAtomSplit lcUn830n1p3
  intro b hmem
  simp only [lcStock830, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi830n1p3q4
  · decide +kernel
  · exact lcBi830n1p3q8
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p4 : lcUAtom 156 8 1 lcStock830 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn830n1p5 : lcUUnaryAt 156 8 1 lcStock830 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p5q3 : lcUBinaryAt 156 8 1 lcStock830 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p5q4 : lcUBinaryAt 156 8 1 lcStock830 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p5q8 : lcUBinaryAt 156 8 1 lcStock830 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi830n1p5q9 : lcUBinaryAt 156 8 1 lcStock830 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p5 : lcUAtom 156 8 1 lcStock830 lcPin5 = false := by
  apply lcUAtomSplit lcUn830n1p5
  intro b hmem
  simp only [lcStock830, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi830n1p5q3
  · exact lcBi830n1p5q4
  · decide +kernel
  · exact lcBi830n1p5q8
  · exact lcBi830n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p8 : lcUAtom 156 8 1 lcStock830 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt830n1p9 : lcUAtom 156 8 1 lcStock830 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed830n1 : lcUFast 156 9 1 lcStock830 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock830, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt830n1p1
  · exact lcAt830n1p2
  · exact lcAt830n1p3
  · exact lcAt830n1p4
  · exact lcAt830n1p5
  · exact lcAt830n1p8
  · exact lcAt830n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed830n2 : lcUFast 156 9 2 lcStock830 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed830n3 : lcUFast 156 9 3 lcStock830 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p0 : lcUAtom 156 8 1 lcStock831 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p1 : lcUAtom 156 8 1 lcStock831 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p2 : lcUAtom 156 8 1 lcStock831 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p3 : lcUAtom 156 8 1 lcStock831 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p4 : lcUAtom 156 8 1 lcStock831 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p5 : lcUAtom 156 8 1 lcStock831 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p8 : lcUAtom 156 8 1 lcStock831 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt831n1p9 : lcUAtom 156 8 1 lcStock831 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed831n1 : lcUFast 156 9 1 lcStock831 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock831, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt831n1p0
  · exact lcAt831n1p1
  · exact lcAt831n1p2
  · exact lcAt831n1p3
  · exact lcAt831n1p4
  · exact lcAt831n1p5
  · exact lcAt831n1p8
  · exact lcAt831n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed831n2 : lcUFast 156 9 2 lcStock831 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn871n1p0 : lcUUnaryAt 156 8 1 lcStock871 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p0q1 : lcUBinaryAt 156 8 1 lcStock871 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p0q2 : lcUBinaryAt 156 8 1 lcStock871 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p0q6 : lcUBinaryAt 156 8 1 lcStock871 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p0q8 : lcUBinaryAt 156 8 1 lcStock871 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p0q9 : lcUBinaryAt 156 8 1 lcStock871 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p0 : lcUAtom 156 8 1 lcStock871 lcPin0 = false := by
  apply lcUAtomSplit lcUn871n1p0
  intro b hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi871n1p0q1
  · exact lcBi871n1p0q2
  · decide +kernel
  · exact lcBi871n1p0q6
  · exact lcBi871n1p0q8
  · exact lcBi871n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn871n1p1 : lcUUnaryAt 156 8 1 lcStock871 lcPin1 = false := by decide +kernel

def lcBi871n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin6, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0a5 : lcUAtom 156 7 1 lcBi871n1p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock871.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi871n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi871n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi871n1p1q2c1h0a0
  · exact lcBi871n1p1q2c1h0a1
  · exact lcBi871n1p1q2c1h0a2
  · exact lcBi871n1p1q2c1h0a3
  · exact lcBi871n1p1q2c1h0a4
  · exact lcBi871n1p1q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q2 : lcUBinaryAt 156 8 1 lcStock871 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi871n1p1q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q6 : lcUBinaryAt 156 8 1 lcStock871 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p1q9 : lcUBinaryAt 156 8 1 lcStock871 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p1 : lcUAtom 156 8 1 lcStock871 lcPin1 = false := by
  apply lcUAtomSplit lcUn871n1p1
  intro b hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi871n1p1q2
  · decide +kernel
  · exact lcBi871n1p1q6
  · decide +kernel
  · exact lcBi871n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn871n1p2 : lcUUnaryAt 156 8 1 lcStock871 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p2q9 : lcUBinaryAt 156 8 1 lcStock871 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p2 : lcUAtom 156 8 1 lcStock871 lcPin2 = false := by
  apply lcUAtomSplit lcUn871n1p2
  intro b hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi871n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn871n1p5 : lcUUnaryAt 156 8 1 lcStock871 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p5q1 : lcUBinaryAt 156 8 1 lcStock871 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p5q2 : lcUBinaryAt 156 8 1 lcStock871 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p5q6 : lcUBinaryAt 156 8 1 lcStock871 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p5q8 : lcUBinaryAt 156 8 1 lcStock871 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi871n1p5q9 : lcUBinaryAt 156 8 1 lcStock871 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p5 : lcUAtom 156 8 1 lcStock871 lcPin5 = false := by
  apply lcUAtomSplit lcUn871n1p5
  intro b hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi871n1p5q1
  · exact lcBi871n1p5q2
  · decide +kernel
  · exact lcBi871n1p5q6
  · exact lcBi871n1p5q8
  · exact lcBi871n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p6 : lcUAtom 156 8 1 lcStock871 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p8 : lcUAtom 156 8 1 lcStock871 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n1p9 : lcUAtom 156 8 1 lcStock871 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed871n1 : lcUFast 156 9 1 lcStock871 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt871n1p0
  · exact lcAt871n1p1
  · exact lcAt871n1p2
  · exact lcAt871n1p5
  · exact lcAt871n1p6
  · exact lcAt871n1p8
  · exact lcAt871n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p0 : lcUAtom 156 8 2 lcStock871 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p1 : lcUAtom 156 8 2 lcStock871 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p2 : lcUAtom 156 8 2 lcStock871 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p5 : lcUAtom 156 8 2 lcStock871 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p6 : lcUAtom 156 8 2 lcStock871 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p8 : lcUAtom 156 8 2 lcStock871 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt871n2p9 : lcUAtom 156 8 2 lcStock871 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed871n2 : lcUFast 156 9 2 lcStock871 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock871, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt871n2p0
  · exact lcAt871n2p1
  · exact lcAt871n2p2
  · exact lcAt871n2p5
  · exact lcAt871n2p6
  · exact lcAt871n2p8
  · exact lcAt871n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed871n3 : lcUFast 156 9 3 lcStock871 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed879n1 : lcUFast 156 9 1 lcStock879 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed879n2 : lcUFast 156 9 2 lcStock879 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed887n1 : lcUFast 156 9 1 lcStock887 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed887n2 : lcUFast 156 9 2 lcStock887 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p0 : lcUAtom 156 8 1 lcStock889 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn889n1p3 : lcUUnaryAt 156 8 1 lcStock889 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p3q4 : lcUBinaryAt 156 8 1 lcStock889 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p3q9 : lcUBinaryAt 156 8 1 lcStock889 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p3 : lcUAtom 156 8 1 lcStock889 lcPin3 = false := by
  apply lcUAtomSplit lcUn889n1p3
  intro b hmem
  simp only [lcStock889, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi889n1p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi889n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p4 : lcUAtom 156 8 1 lcStock889 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn889n1p5 : lcUUnaryAt 156 8 1 lcStock889 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p5q3 : lcUBinaryAt 156 8 1 lcStock889 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p5q4 : lcUBinaryAt 156 8 1 lcStock889 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p5q6 : lcUBinaryAt 156 8 1 lcStock889 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p5q8 : lcUBinaryAt 156 8 1 lcStock889 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p5q9 : lcUBinaryAt 156 8 1 lcStock889 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p5 : lcUAtom 156 8 1 lcStock889 lcPin5 = false := by
  apply lcUAtomSplit lcUn889n1p5
  intro b hmem
  simp only [lcStock889, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi889n1p5q3
  · exact lcBi889n1p5q4
  · decide +kernel
  · exact lcBi889n1p5q6
  · exact lcBi889n1p5q8
  · exact lcBi889n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn889n1p6 : lcUUnaryAt 156 8 1 lcStock889 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p6q3 : lcUBinaryAt 156 8 1 lcStock889 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p6q4 : lcUBinaryAt 156 8 1 lcStock889 lcPin6 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p6q8 : lcUBinaryAt 156 8 1 lcStock889 lcPin6 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi889n1p6q9 : lcUBinaryAt 156 8 1 lcStock889 lcPin6 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p6 : lcUAtom 156 8 1 lcStock889 lcPin6 = false := by
  apply lcUAtomSplit lcUn889n1p6
  intro b hmem
  simp only [lcStock889, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi889n1p6q3
  · exact lcBi889n1p6q4
  · decide +kernel
  · decide +kernel
  · exact lcBi889n1p6q8
  · exact lcBi889n1p6q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p8 : lcUAtom 156 8 1 lcStock889 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt889n1p9 : lcUAtom 156 8 1 lcStock889 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed889n1 : lcUFast 156 9 1 lcStock889 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock889, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt889n1p0
  · exact lcAt889n1p3
  · exact lcAt889n1p4
  · exact lcAt889n1p5
  · exact lcAt889n1p6
  · exact lcAt889n1p8
  · exact lcAt889n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed889n2 : lcUFast 156 9 2 lcStock889 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed889n3 : lcUFast 156 9 3 lcStock889 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed891n1 : lcUFast 156 9 1 lcStock891 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed891n2 : lcUFast 156 9 2 lcStock891 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed893n1 : lcUFast 156 9 1 lcStock893 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed893n2 : lcUFast 156 9 2 lcStock893 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed894n1 : lcUFast 156 9 1 lcStock894 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed894n2 : lcUFast 156 9 2 lcStock894 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed895n1 : lcUFast 156 9 1 lcStock895 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn935n1p0 : lcUUnaryAt 156 8 1 lcStock935 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p0q1 : lcUBinaryAt 156 8 1 lcStock935 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p0q2 : lcUBinaryAt 156 8 1 lcStock935 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p0q7 : lcUBinaryAt 156 8 1 lcStock935 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p0q8 : lcUBinaryAt 156 8 1 lcStock935 lcPin0 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p0q9 : lcUBinaryAt 156 8 1 lcStock935 lcPin0 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p0 : lcUAtom 156 8 1 lcStock935 lcPin0 = false := by
  apply lcUAtomSplit lcUn935n1p0
  intro b hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi935n1p0q1
  · exact lcBi935n1p0q2
  · decide +kernel
  · exact lcBi935n1p0q7
  · exact lcBi935n1p0q8
  · exact lcBi935n1p0q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn935n1p1 : lcUUnaryAt 156 8 1 lcStock935 lcPin1 = false := by decide +kernel

def lcBi935n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin5, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0a5 : lcUAtom 156 7 1 lcBi935n1p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock935.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi935n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi935n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi935n1p1q2c1h0a0
  · exact lcBi935n1p1q2c1h0a1
  · exact lcBi935n1p1q2c1h0a2
  · exact lcBi935n1p1q2c1h0a3
  · exact lcBi935n1p1q2c1h0a4
  · exact lcBi935n1p1q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q2 : lcUBinaryAt 156 8 1 lcStock935 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi935n1p1q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q7 : lcUBinaryAt 156 8 1 lcStock935 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p1q9 : lcUBinaryAt 156 8 1 lcStock935 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p1 : lcUAtom 156 8 1 lcStock935 lcPin1 = false := by
  apply lcUAtomSplit lcUn935n1p1
  intro b hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi935n1p1q2
  · decide +kernel
  · exact lcBi935n1p1q7
  · decide +kernel
  · exact lcBi935n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn935n1p2 : lcUUnaryAt 156 8 1 lcStock935 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p2q9 : lcUBinaryAt 156 8 1 lcStock935 lcPin2 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p2 : lcUAtom 156 8 1 lcStock935 lcPin2 = false := by
  apply lcUAtomSplit lcUn935n1p2
  intro b hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi935n1p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn935n1p5 : lcUUnaryAt 156 8 1 lcStock935 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p5q1 : lcUBinaryAt 156 8 1 lcStock935 lcPin5 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p5q2 : lcUBinaryAt 156 8 1 lcStock935 lcPin5 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p5q7 : lcUBinaryAt 156 8 1 lcStock935 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p5q8 : lcUBinaryAt 156 8 1 lcStock935 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi935n1p5q9 : lcUBinaryAt 156 8 1 lcStock935 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p5 : lcUAtom 156 8 1 lcStock935 lcPin5 = false := by
  apply lcUAtomSplit lcUn935n1p5
  intro b hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi935n1p5q1
  · exact lcBi935n1p5q2
  · decide +kernel
  · exact lcBi935n1p5q7
  · exact lcBi935n1p5q8
  · exact lcBi935n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p7 : lcUAtom 156 8 1 lcStock935 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p8 : lcUAtom 156 8 1 lcStock935 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n1p9 : lcUAtom 156 8 1 lcStock935 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed935n1 : lcUFast 156 9 1 lcStock935 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt935n1p0
  · exact lcAt935n1p1
  · exact lcAt935n1p2
  · exact lcAt935n1p5
  · exact lcAt935n1p7
  · exact lcAt935n1p8
  · exact lcAt935n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p0 : lcUAtom 156 8 2 lcStock935 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p1 : lcUAtom 156 8 2 lcStock935 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p2 : lcUAtom 156 8 2 lcStock935 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p5 : lcUAtom 156 8 2 lcStock935 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p7 : lcUAtom 156 8 2 lcStock935 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p8 : lcUAtom 156 8 2 lcStock935 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt935n2p9 : lcUAtom 156 8 2 lcStock935 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed935n2 : lcUFast 156 9 2 lcStock935 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock935, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt935n2p0
  · exact lcAt935n2p1
  · exact lcAt935n2p2
  · exact lcAt935n2p5
  · exact lcAt935n2p7
  · exact lcAt935n2p8
  · exact lcAt935n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed935n3 : lcUFast 156 9 3 lcStock935 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed943n1 : lcUFast 156 9 1 lcStock943 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed943n2 : lcUFast 156 9 2 lcStock943 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed951n1 : lcUFast 156 9 1 lcStock951 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed951n2 : lcUFast 156 9 2 lcStock951 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p0 : lcUAtom 156 8 1 lcStock953 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn953n1p3 : lcUUnaryAt 156 8 1 lcStock953 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p3q4 : lcUBinaryAt 156 8 1 lcStock953 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p3q9 : lcUBinaryAt 156 8 1 lcStock953 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p3 : lcUAtom 156 8 1 lcStock953 lcPin3 = false := by
  apply lcUAtomSplit lcUn953n1p3
  intro b hmem
  simp only [lcStock953, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi953n1p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi953n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p4 : lcUAtom 156 8 1 lcStock953 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn953n1p5 : lcUUnaryAt 156 8 1 lcStock953 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p5q3 : lcUBinaryAt 156 8 1 lcStock953 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p5q4 : lcUBinaryAt 156 8 1 lcStock953 lcPin5 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p5q7 : lcUBinaryAt 156 8 1 lcStock953 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p5q8 : lcUBinaryAt 156 8 1 lcStock953 lcPin5 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p5q9 : lcUBinaryAt 156 8 1 lcStock953 lcPin5 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p5 : lcUAtom 156 8 1 lcStock953 lcPin5 = false := by
  apply lcUAtomSplit lcUn953n1p5
  intro b hmem
  simp only [lcStock953, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi953n1p5q3
  · exact lcBi953n1p5q4
  · decide +kernel
  · exact lcBi953n1p5q7
  · exact lcBi953n1p5q8
  · exact lcBi953n1p5q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn953n1p7 : lcUUnaryAt 156 8 1 lcStock953 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p7q3 : lcUBinaryAt 156 8 1 lcStock953 lcPin7 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p7q4 : lcUBinaryAt 156 8 1 lcStock953 lcPin7 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p7q8 : lcUBinaryAt 156 8 1 lcStock953 lcPin7 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi953n1p7q9 : lcUBinaryAt 156 8 1 lcStock953 lcPin7 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p7 : lcUAtom 156 8 1 lcStock953 lcPin7 = false := by
  apply lcUAtomSplit lcUn953n1p7
  intro b hmem
  simp only [lcStock953, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi953n1p7q3
  · exact lcBi953n1p7q4
  · decide +kernel
  · decide +kernel
  · exact lcBi953n1p7q8
  · exact lcBi953n1p7q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p8 : lcUAtom 156 8 1 lcStock953 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt953n1p9 : lcUAtom 156 8 1 lcStock953 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed953n1 : lcUFast 156 9 1 lcStock953 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock953, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt953n1p0
  · exact lcAt953n1p3
  · exact lcAt953n1p4
  · exact lcAt953n1p5
  · exact lcAt953n1p7
  · exact lcAt953n1p8
  · exact lcAt953n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed953n2 : lcUFast 156 9 2 lcStock953 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed953n3 : lcUFast 156 9 3 lcStock953 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed955n1 : lcUFast 156 9 1 lcStock955 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed955n2 : lcUFast 156 9 2 lcStock955 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed957n1 : lcUFast 156 9 1 lcStock957 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed957n2 : lcUFast 156 9 2 lcStock957 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed958n1 : lcUFast 156 9 1 lcStock958 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed958n2 : lcUFast 156 9 2 lcStock958 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed959n1 : lcUFast 156 9 1 lcStock959 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn967n1p0 : lcUUnaryAt 156 8 1 lcStock967 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q1 : lcUBinaryAt 156 8 1 lcStock967 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q2 : lcUBinaryAt 156 8 1 lcStock967 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q6 : lcUBinaryAt 156 8 1 lcStock967 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q7 : lcUBinaryAt 156 8 1 lcStock967 lcPin0 lcPin7 = false := by decide +kernel

def lcBi967n1p0q8c1h0s : List Nat := [(lcPin0 ||| lcPin8), lcPin1, lcPin2, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a0 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s (lcPin0 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a1 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a2 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a3 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a4 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0a5 : lcUAtom 156 7 1 lcBi967n1p0q8c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8c1h0 : lcUFast 156 8 1 ((lcPin0 ||| lcPin8) :: ((lcStock967.erase lcPin0).erase lcPin8)) = false := by
  change lcUFast 156 8 1 lcBi967n1p0q8c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi967n1p0q8c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi967n1p0q8c1h0a0
  · exact lcBi967n1p0q8c1h0a1
  · exact lcBi967n1p0q8c1h0a2
  · exact lcBi967n1p0q8c1h0a3
  · exact lcBi967n1p0q8c1h0a4
  · exact lcBi967n1p0q8c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p0q8 : lcUBinaryAt 156 8 1 lcStock967 lcPin0 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi967n1p0q8c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p0 : lcUAtom 156 8 1 lcStock967 lcPin0 = false := by
  apply lcUAtomSplit lcUn967n1p0
  intro b hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi967n1p0q1
  · exact lcBi967n1p0q2
  · exact lcBi967n1p0q6
  · exact lcBi967n1p0q7
  · exact lcBi967n1p0q8
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn967n1p1 : lcUUnaryAt 156 8 1 lcStock967 lcPin1 = false := by decide +kernel

def lcBi967n1p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin6, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a0 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a1 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a2 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a3 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a4 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0a5 : lcUAtom 156 7 1 lcBi967n1p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2c1h0 : lcUFast 156 8 1 ((lcPin1 ||| lcPin2) :: ((lcStock967.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 1 lcBi967n1p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi967n1p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi967n1p1q2c1h0a0
  · exact lcBi967n1p1q2c1h0a1
  · exact lcBi967n1p1q2c1h0a2
  · exact lcBi967n1p1q2c1h0a3
  · exact lcBi967n1p1q2c1h0a4
  · exact lcBi967n1p1q2c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q2 : lcUBinaryAt 156 8 1 lcStock967 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi967n1p1q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q8 : lcUBinaryAt 156 8 1 lcStock967 lcPin1 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p1q9 : lcUBinaryAt 156 8 1 lcStock967 lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p1 : lcUAtom 156 8 1 lcStock967 lcPin1 = false := by
  apply lcUAtomSplit lcUn967n1p1
  intro b hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi967n1p1q2
  · decide +kernel
  · decide +kernel
  · exact lcBi967n1p1q8
  · exact lcBi967n1p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p2 : lcUAtom 156 8 1 lcStock967 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn967n1p6 : lcUUnaryAt 156 8 1 lcStock967 lcPin6 = false := by decide +kernel

def lcBi967n1p6q7c1h0s : List Nat := [(lcPin6 ||| lcPin7), lcPin0, lcPin1, lcPin2, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a0 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s (lcPin6 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a1 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a2 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a3 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a4 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0a5 : lcUAtom 156 7 1 lcBi967n1p6q7c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7c1h0 : lcUFast 156 8 1 ((lcPin6 ||| lcPin7) :: ((lcStock967.erase lcPin6).erase lcPin7)) = false := by
  change lcUFast 156 8 1 lcBi967n1p6q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi967n1p6q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi967n1p6q7c1h0a0
  · exact lcBi967n1p6q7c1h0a1
  · exact lcBi967n1p6q7c1h0a2
  · exact lcBi967n1p6q7c1h0a3
  · exact lcBi967n1p6q7c1h0a4
  · exact lcBi967n1p6q7c1h0a5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q7 : lcUBinaryAt 156 8 1 lcStock967 lcPin6 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi967n1p6q7c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q8 : lcUBinaryAt 156 8 1 lcStock967 lcPin6 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p6q9 : lcUBinaryAt 156 8 1 lcStock967 lcPin6 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p6 : lcUAtom 156 8 1 lcStock967 lcPin6 = false := by
  apply lcUAtomSplit lcUn967n1p6
  intro b hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi967n1p6q7
  · exact lcBi967n1p6q8
  · exact lcBi967n1p6q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn967n1p7 : lcUUnaryAt 156 8 1 lcStock967 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p7q8 : lcUBinaryAt 156 8 1 lcStock967 lcPin7 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi967n1p7q9 : lcUBinaryAt 156 8 1 lcStock967 lcPin7 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p7 : lcUAtom 156 8 1 lcStock967 lcPin7 = false := by
  apply lcUAtomSplit lcUn967n1p7
  intro b hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi967n1p7q8
  · exact lcBi967n1p7q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p8 : lcUAtom 156 8 1 lcStock967 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n1p9 : lcUAtom 156 8 1 lcStock967 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed967n1 : lcUFast 156 9 1 lcStock967 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt967n1p0
  · exact lcAt967n1p1
  · exact lcAt967n1p2
  · exact lcAt967n1p6
  · exact lcAt967n1p7
  · exact lcAt967n1p8
  · exact lcAt967n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p0 : lcUAtom 156 8 2 lcStock967 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p1 : lcUAtom 156 8 2 lcStock967 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p2 : lcUAtom 156 8 2 lcStock967 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p6 : lcUAtom 156 8 2 lcStock967 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p7 : lcUAtom 156 8 2 lcStock967 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p8 : lcUAtom 156 8 2 lcStock967 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt967n2p9 : lcUAtom 156 8 2 lcStock967 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed967n2 : lcUFast 156 9 2 lcStock967 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock967, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt967n2p0
  · exact lcAt967n2p1
  · exact lcAt967n2p2
  · exact lcAt967n2p6
  · exact lcAt967n2p7
  · exact lcAt967n2p8
  · exact lcAt967n2p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed967n3 : lcUFast 156 9 3 lcStock967 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed975n1 : lcUFast 156 9 1 lcStock975 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed975n2 : lcUFast 156 9 2 lcStock975 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed983n1 : lcUFast 156 9 1 lcStock983 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed983n2 : lcUFast 156 9 2 lcStock983 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p0 : lcUAtom 156 8 1 lcStock985 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn985n1p3 : lcUUnaryAt 156 8 1 lcStock985 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p3q4 : lcUBinaryAt 156 8 1 lcStock985 lcPin3 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p3q9 : lcUBinaryAt 156 8 1 lcStock985 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p3 : lcUAtom 156 8 1 lcStock985 lcPin3 = false := by
  apply lcUAtomSplit lcUn985n1p3
  intro b hmem
  simp only [lcStock985, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi985n1p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi985n1p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p4 : lcUAtom 156 8 1 lcStock985 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn985n1p6 : lcUUnaryAt 156 8 1 lcStock985 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p6q3 : lcUBinaryAt 156 8 1 lcStock985 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p6q4 : lcUBinaryAt 156 8 1 lcStock985 lcPin6 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p6q7 : lcUBinaryAt 156 8 1 lcStock985 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p6q8 : lcUBinaryAt 156 8 1 lcStock985 lcPin6 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi985n1p6q9 : lcUBinaryAt 156 8 1 lcStock985 lcPin6 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p6 : lcUAtom 156 8 1 lcStock985 lcPin6 = false := by
  apply lcUAtomSplit lcUn985n1p6
  intro b hmem
  simp only [lcStock985, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact lcBi985n1p6q3
  · exact lcBi985n1p6q4
  · decide +kernel
  · exact lcBi985n1p6q7
  · exact lcBi985n1p6q8
  · exact lcBi985n1p6q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p7 : lcUAtom 156 8 1 lcStock985 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p8 : lcUAtom 156 8 1 lcStock985 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt985n1p9 : lcUAtom 156 8 1 lcStock985 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed985n1 : lcUFast 156 9 1 lcStock985 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock985, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt985n1p0
  · exact lcAt985n1p3
  · exact lcAt985n1p4
  · exact lcAt985n1p6
  · exact lcAt985n1p7
  · exact lcAt985n1p8
  · exact lcAt985n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed985n2 : lcUFast 156 9 2 lcStock985 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed985n3 : lcUFast 156 9 3 lcStock985 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed987n1 : lcUFast 156 9 1 lcStock987 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed987n2 : lcUFast 156 9 2 lcStock987 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed989n1 : lcUFast 156 9 1 lcStock989 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed989n2 : lcUFast 156 9 2 lcStock989 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p1 : lcUAtom 156 8 1 lcStock990 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p2 : lcUAtom 156 8 1 lcStock990 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p3 : lcUAtom 156 8 1 lcStock990 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p4 : lcUAtom 156 8 1 lcStock990 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p6 : lcUAtom 156 8 1 lcStock990 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p7 : lcUAtom 156 8 1 lcStock990 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p8 : lcUAtom 156 8 1 lcStock990 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt990n1p9 : lcUAtom 156 8 1 lcStock990 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed990n1 : lcUFast 156 9 1 lcStock990 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock990, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt990n1p1
  · exact lcAt990n1p2
  · exact lcAt990n1p3
  · exact lcAt990n1p4
  · exact lcAt990n1p6
  · exact lcAt990n1p7
  · exact lcAt990n1p8
  · exact lcAt990n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed990n2 : lcUFast 156 9 2 lcStock990 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed991n1 : lcUFast 156 9 1 lcStock991 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p0 : lcUAtom 156 8 1 lcStock999 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p1 : lcUAtom 156 8 1 lcStock999 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p2 : lcUAtom 156 8 1 lcStock999 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p5 : lcUAtom 156 8 1 lcStock999 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p6 : lcUAtom 156 8 1 lcStock999 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p7 : lcUAtom 156 8 1 lcStock999 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p8 : lcUAtom 156 8 1 lcStock999 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt999n1p9 : lcUAtom 156 8 1 lcStock999 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed999n1 : lcUFast 156 9 1 lcStock999 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock999, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt999n1p0
  · exact lcAt999n1p1
  · exact lcAt999n1p2
  · exact lcAt999n1p5
  · exact lcAt999n1p6
  · exact lcAt999n1p7
  · exact lcAt999n1p8
  · exact lcAt999n1p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed999n2 : lcUFast 156 9 2 lcStock999 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1007n1 : lcUFast 156 9 1 lcStock1007 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1015n1 : lcUFast 156 9 1 lcStock1015 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1017n1 : lcUFast 156 9 1 lcStock1017 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1017n2 : lcUFast 156 9 2 lcStock1017 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1019n1 : lcUFast 156 9 1 lcStock1019 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1021n1 : lcUFast 156 9 1 lcStock1021 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1022n1 : lcUFast 156 9 1 lcStock1022 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p0 : lcUUnaryAt 156 8 0 lcStock1023 lcPin0 = false := by decide +kernel

def lcBi1023n0p0q8c1h0s : List Nat := [(lcPin0 ||| lcPin8), lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s (lcPin0 ||| lcPin8) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p0q8c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8c1h0 : lcUFast 156 8 0 ((lcPin0 ||| lcPin8) :: ((lcStock1023.erase lcPin0).erase lcPin8)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p0q8c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p0q8c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p0q8c1h0a0
  · exact lcBi1023n0p0q8c1h0a1
  · exact lcBi1023n0p0q8c1h0a2
  · exact lcBi1023n0p0q8c1h0a3
  · exact lcBi1023n0p0q8c1h0a4
  · exact lcBi1023n0p0q8c1h0a5
  · exact lcBi1023n0p0q8c1h0a6
  · exact lcBi1023n0p0q8c1h0a7
  · exact lcBi1023n0p0q8c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p0q8 : lcUBinaryAt 156 8 0 lcStock1023 lcPin0 lcPin8 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p0q8c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p0 : lcUAtom 156 8 0 lcStock1023 lcPin0 = false := by
  apply lcUAtomSplit lcUn1023n0p0
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p0q8
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p1 : lcUUnaryAt 156 8 0 lcStock1023 lcPin1 = false := by decide +kernel

def lcBi1023n0p1q2c1h0s : List Nat := [(lcPin1 ||| lcPin2), lcPin0, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s (lcPin1 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p1q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2c1h0 : lcUFast 156 8 0 ((lcPin1 ||| lcPin2) :: ((lcStock1023.erase lcPin1).erase lcPin2)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p1q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p1q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p1q2c1h0a0
  · exact lcBi1023n0p1q2c1h0a1
  · exact lcBi1023n0p1q2c1h0a2
  · exact lcBi1023n0p1q2c1h0a3
  · exact lcBi1023n0p1q2c1h0a4
  · exact lcBi1023n0p1q2c1h0a5
  · exact lcBi1023n0p1q2c1h0a6
  · exact lcBi1023n0p1q2c1h0a7
  · exact lcBi1023n0p1q2c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q2 : lcUBinaryAt 156 8 0 lcStock1023 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p1q2c1h0]
  decide +kernel

def lcBi1023n0p1q6c1h0s : List Nat := [(lcPin1 ||| lcPin6), lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s (lcPin1 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p1q6c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6c1h0 : lcUFast 156 8 0 ((lcPin1 ||| lcPin6) :: ((lcStock1023.erase lcPin1).erase lcPin6)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p1q6c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p1q6c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p1q6c1h0a0
  · exact lcBi1023n0p1q6c1h0a1
  · exact lcBi1023n0p1q6c1h0a2
  · exact lcBi1023n0p1q6c1h0a3
  · exact lcBi1023n0p1q6c1h0a4
  · exact lcBi1023n0p1q6c1h0a5
  · exact lcBi1023n0p1q6c1h0a6
  · exact lcBi1023n0p1q6c1h0a7
  · exact lcBi1023n0p1q6c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q6 : lcUBinaryAt 156 8 0 lcStock1023 lcPin1 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p1q6c1h0]
  decide +kernel

def lcBi1023n0p1q7c1h0s : List Nat := [(lcPin1 ||| lcPin7), lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s (lcPin1 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p1q7c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7c1h0 : lcUFast 156 8 0 ((lcPin1 ||| lcPin7) :: ((lcStock1023.erase lcPin1).erase lcPin7)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p1q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p1q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p1q7c1h0a0
  · exact lcBi1023n0p1q7c1h0a1
  · exact lcBi1023n0p1q7c1h0a2
  · exact lcBi1023n0p1q7c1h0a3
  · exact lcBi1023n0p1q7c1h0a4
  · exact lcBi1023n0p1q7c1h0a5
  · exact lcBi1023n0p1q7c1h0a6
  · exact lcBi1023n0p1q7c1h0a7
  · exact lcBi1023n0p1q7c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q7 : lcUBinaryAt 156 8 0 lcStock1023 lcPin1 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p1q7c1h0]
  decide +kernel

def lcBi1023n0p1q9c1h0s : List Nat := [(lcPin1 ||| lcPin9), lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s (lcPin1 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p1q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9c1h0 : lcUFast 156 8 0 ((lcPin1 ||| lcPin9) :: ((lcStock1023.erase lcPin1).erase lcPin9)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p1q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p1q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p1q9c1h0a0
  · exact lcBi1023n0p1q9c1h0a1
  · exact lcBi1023n0p1q9c1h0a2
  · exact lcBi1023n0p1q9c1h0a3
  · exact lcBi1023n0p1q9c1h0a4
  · exact lcBi1023n0p1q9c1h0a5
  · exact lcBi1023n0p1q9c1h0a6
  · exact lcBi1023n0p1q9c1h0a7
  · exact lcBi1023n0p1q9c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p1q9 : lcUBinaryAt 156 8 0 lcStock1023 lcPin1 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p1q9c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p1 : lcUAtom 156 8 0 lcStock1023 lcPin1 = false := by
  apply lcUAtomSplit lcUn1023n0p1
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p1q2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p1q6
  · exact lcBi1023n0p1q7
  · decide +kernel
  · exact lcBi1023n0p1q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p2 : lcUUnaryAt 156 8 0 lcStock1023 lcPin2 = false := by decide +kernel

def lcBi1023n0p2q9c1h0s : List Nat := [(lcPin2 ||| lcPin9), lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s (lcPin2 ||| lcPin9) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p2q9c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9c1h0 : lcUFast 156 8 0 ((lcPin2 ||| lcPin9) :: ((lcStock1023.erase lcPin2).erase lcPin9)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p2q9c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p2q9c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p2q9c1h0a0
  · exact lcBi1023n0p2q9c1h0a1
  · exact lcBi1023n0p2q9c1h0a2
  · exact lcBi1023n0p2q9c1h0a3
  · exact lcBi1023n0p2q9c1h0a4
  · exact lcBi1023n0p2q9c1h0a5
  · exact lcBi1023n0p2q9c1h0a6
  · exact lcBi1023n0p2q9c1h0a7
  · exact lcBi1023n0p2q9c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p2q9 : lcUBinaryAt 156 8 0 lcStock1023 lcPin2 lcPin9 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p2q9c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p2 : lcUAtom 156 8 0 lcStock1023 lcPin2 = false := by
  apply lcUAtomSplit lcUn1023n0p2
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p2q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p3 : lcUUnaryAt 156 8 0 lcStock1023 lcPin3 = false := by decide +kernel

def lcBi1023n0p3q4c1h0s : List Nat := [(lcPin3 ||| lcPin4), lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s (lcPin3 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2u : lcUUnaryAt 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2b3 : lcUBinaryAt 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2b5 : lcUBinaryAt 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2b6 : lcUBinaryAt 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2b8 : lcUBinaryAt 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin1 = false := by
  apply lcUAtomSplit lcBi1023n0p3q4c1h0a2u
  intro b hmem
  simp only [lcBi1023n0p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p3q4c1h0a2b3
  · decide +kernel
  · exact lcBi1023n0p3q4c1h0a2b5
  · exact lcBi1023n0p3q4c1h0a2b6
  · decide +kernel
  · exact lcBi1023n0p3q4c1h0a2b8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p3q4c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4c1h0 : lcUFast 156 8 0 ((lcPin3 ||| lcPin4) :: ((lcStock1023.erase lcPin3).erase lcPin4)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p3q4c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p3q4c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p3q4c1h0a0
  · exact lcBi1023n0p3q4c1h0a1
  · exact lcBi1023n0p3q4c1h0a2
  · exact lcBi1023n0p3q4c1h0a3
  · exact lcBi1023n0p3q4c1h0a4
  · exact lcBi1023n0p3q4c1h0a5
  · exact lcBi1023n0p3q4c1h0a6
  · exact lcBi1023n0p3q4c1h0a7
  · exact lcBi1023n0p3q4c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q4 : lcUBinaryAt 156 8 0 lcStock1023 lcPin3 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p3q4c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q8 : lcUBinaryAt 156 8 0 lcStock1023 lcPin3 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p3q9 : lcUBinaryAt 156 8 0 lcStock1023 lcPin3 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p3 : lcUAtom 156 8 0 lcStock1023 lcPin3 = false := by
  apply lcUAtomSplit lcUn1023n0p3
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p3q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p3q8
  · exact lcBi1023n0p3q9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p4 : lcUAtom 156 8 0 lcStock1023 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p5 : lcUUnaryAt 156 8 0 lcStock1023 lcPin5 = false := by decide +kernel

def lcBi1023n0p5q0c1h0s : List Nat := [(lcPin5 ||| lcPin0), lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s (lcPin5 ||| lcPin0) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p5q0c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0c1h0 : lcUFast 156 8 0 ((lcPin5 ||| lcPin0) :: ((lcStock1023.erase lcPin5).erase lcPin0)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p5q0c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p5q0c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p5q0c1h0a0
  · exact lcBi1023n0p5q0c1h0a1
  · exact lcBi1023n0p5q0c1h0a2
  · exact lcBi1023n0p5q0c1h0a3
  · exact lcBi1023n0p5q0c1h0a4
  · exact lcBi1023n0p5q0c1h0a5
  · exact lcBi1023n0p5q0c1h0a6
  · exact lcBi1023n0p5q0c1h0a7
  · exact lcBi1023n0p5q0c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p5q0 : lcUBinaryAt 156 8 0 lcStock1023 lcPin5 lcPin0 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p5q0c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p5 : lcUAtom 156 8 0 lcStock1023 lcPin5 = false := by
  apply lcUAtomSplit lcUn1023n0p5
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p5q0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p6 : lcUUnaryAt 156 8 0 lcStock1023 lcPin6 = false := by decide +kernel

def lcBi1023n0p6q2c1h0s : List Nat := [(lcPin6 ||| lcPin2), lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s (lcPin6 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p6q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2c1h0 : lcUFast 156 8 0 ((lcPin6 ||| lcPin2) :: ((lcStock1023.erase lcPin6).erase lcPin2)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p6q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p6q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p6q2c1h0a0
  · exact lcBi1023n0p6q2c1h0a1
  · exact lcBi1023n0p6q2c1h0a2
  · exact lcBi1023n0p6q2c1h0a3
  · exact lcBi1023n0p6q2c1h0a4
  · exact lcBi1023n0p6q2c1h0a5
  · exact lcBi1023n0p6q2c1h0a6
  · exact lcBi1023n0p6q2c1h0a7
  · exact lcBi1023n0p6q2c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q2 : lcUBinaryAt 156 8 0 lcStock1023 lcPin6 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p6q2c1h0]
  decide +kernel

def lcBi1023n0p6q7c1h0s : List Nat := [(lcPin6 ||| lcPin7), lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s (lcPin6 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p6q7c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7c1h0 : lcUFast 156 8 0 ((lcPin6 ||| lcPin7) :: ((lcStock1023.erase lcPin6).erase lcPin7)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p6q7c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p6q7c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p6q7c1h0a0
  · exact lcBi1023n0p6q7c1h0a1
  · exact lcBi1023n0p6q7c1h0a2
  · exact lcBi1023n0p6q7c1h0a3
  · exact lcBi1023n0p6q7c1h0a4
  · exact lcBi1023n0p6q7c1h0a5
  · exact lcBi1023n0p6q7c1h0a6
  · exact lcBi1023n0p6q7c1h0a7
  · exact lcBi1023n0p6q7c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p6q7 : lcUBinaryAt 156 8 0 lcStock1023 lcPin6 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p6q7c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p6 : lcUAtom 156 8 0 lcStock1023 lcPin6 = false := by
  apply lcUAtomSplit lcUn1023n0p6
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p6q2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p6q7
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p7 : lcUUnaryAt 156 8 0 lcStock1023 lcPin7 = false := by decide +kernel

def lcBi1023n0p7q2c1h0s : List Nat := [(lcPin7 ||| lcPin2), lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a0 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s (lcPin7 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a1 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a2 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a3 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a4 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a5 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a6 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a7 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0a8 : lcUAtom 156 7 0 lcBi1023n0p7q2c1h0s lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2c1h0 : lcUFast 156 8 0 ((lcPin7 ||| lcPin2) :: ((lcStock1023.erase lcPin7).erase lcPin2)) = false := by
  change lcUFast 156 8 0 lcBi1023n0p7q2c1h0s = false
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcBi1023n0p7q2c1h0s, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcBi1023n0p7q2c1h0a0
  · exact lcBi1023n0p7q2c1h0a1
  · exact lcBi1023n0p7q2c1h0a2
  · exact lcBi1023n0p7q2c1h0a3
  · exact lcBi1023n0p7q2c1h0a4
  · exact lcBi1023n0p7q2c1h0a5
  · exact lcBi1023n0p7q2c1h0a6
  · exact lcBi1023n0p7q2c1h0a7
  · exact lcBi1023n0p7q2c1h0a8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p7q2 : lcUBinaryAt 156 8 0 lcStock1023 lcPin7 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcBi1023n0p7q2c1h0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p7 : lcUAtom 156 8 0 lcStock1023 lcPin7 = false := by
  apply lcUAtomSplit lcUn1023n0p7
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p7q2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUn1023n0p8 : lcUUnaryAt 156 8 0 lcStock1023 lcPin8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBi1023n0p8q4 : lcUBinaryAt 156 8 0 lcStock1023 lcPin8 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p8 : lcUAtom 156 8 0 lcStock1023 lcPin8 = false := by
  apply lcUAtomSplit lcUn1023n0p8
  intro b hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcBi1023n0p8q4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAt1023n0p9 : lcUAtom 156 8 0 lcStock1023 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1023n0 : lcUFast 156 9 0 lcStock1023 = false := by
  apply lcUFront (by decide +kernel)
  intro a hmem
  simp only [lcStock1023, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAt1023n0p0
  · exact lcAt1023n0p1
  · exact lcAt1023n0p2
  · exact lcAt1023n0p3
  · exact lcAt1023n0p4
  · exact lcAt1023n0p5
  · exact lcAt1023n0p6
  · exact lcAt1023n0p7
  · exact lcAt1023n0p8
  · exact lcAt1023n0p9


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAllClosed : ∀ i ∈ lcHardCases, lcUFast 156 9 i.2 i.1 = false := by
  intro i hi
  simp only [lcHardCases, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcClosed487n1
  · exact lcClosed487n2
  · exact lcClosed487n3
  · exact lcClosed495n1
  · exact lcClosed495n2
  · exact lcClosed503n1
  · exact lcClosed503n2
  · exact lcClosed505n1
  · exact lcClosed505n2
  · exact lcClosed505n3
  · exact lcClosed507n1
  · exact lcClosed507n2
  · exact lcClosed509n1
  · exact lcClosed509n2
  · exact lcClosed510n1
  · exact lcClosed510n2
  · exact lcClosed511n1
  · exact lcClosed743n1
  · exact lcClosed743n2
  · exact lcClosed743n3
  · exact lcClosed751n1
  · exact lcClosed751n2
  · exact lcClosed759n1
  · exact lcClosed759n2
  · exact lcClosed761n1
  · exact lcClosed761n2
  · exact lcClosed761n3
  · exact lcClosed763n1
  · exact lcClosed763n2
  · exact lcClosed765n1
  · exact lcClosed765n2
  · exact lcClosed766n1
  · exact lcClosed766n2
  · exact lcClosed767n1
  · exact lcClosed807n1
  · exact lcClosed807n2
  · exact lcClosed807n3
  · exact lcClosed807n4
  · exact lcClosed815n1
  · exact lcClosed815n2
  · exact lcClosed815n3
  · exact lcClosed823n1
  · exact lcClosed823n2
  · exact lcClosed823n3
  · exact lcClosed825n1
  · exact lcClosed825n2
  · exact lcClosed825n3
  · exact lcClosed825n4
  · exact lcClosed827n1
  · exact lcClosed827n2
  · exact lcClosed827n3
  · exact lcClosed829n1
  · exact lcClosed829n2
  · exact lcClosed829n3
  · exact lcClosed830n1
  · exact lcClosed830n2
  · exact lcClosed830n3
  · exact lcClosed831n1
  · exact lcClosed831n2
  · exact lcClosed871n1
  · exact lcClosed871n2
  · exact lcClosed871n3
  · exact lcClosed879n1
  · exact lcClosed879n2
  · exact lcClosed887n1
  · exact lcClosed887n2
  · exact lcClosed889n1
  · exact lcClosed889n2
  · exact lcClosed889n3
  · exact lcClosed891n1
  · exact lcClosed891n2
  · exact lcClosed893n1
  · exact lcClosed893n2
  · exact lcClosed894n1
  · exact lcClosed894n2
  · exact lcClosed895n1
  · exact lcClosed935n1
  · exact lcClosed935n2
  · exact lcClosed935n3
  · exact lcClosed943n1
  · exact lcClosed943n2
  · exact lcClosed951n1
  · exact lcClosed951n2
  · exact lcClosed953n1
  · exact lcClosed953n2
  · exact lcClosed953n3
  · exact lcClosed955n1
  · exact lcClosed955n2
  · exact lcClosed957n1
  · exact lcClosed957n2
  · exact lcClosed958n1
  · exact lcClosed958n2
  · exact lcClosed959n1
  · exact lcClosed967n1
  · exact lcClosed967n2
  · exact lcClosed967n3
  · exact lcClosed975n1
  · exact lcClosed975n2
  · exact lcClosed983n1
  · exact lcClosed983n2
  · exact lcClosed985n1
  · exact lcClosed985n2
  · exact lcClosed985n3
  · exact lcClosed987n1
  · exact lcClosed987n2
  · exact lcClosed989n1
  · exact lcClosed989n2
  · exact lcClosed990n1
  · exact lcClosed990n2
  · exact lcClosed991n1
  · exact lcClosed999n1
  · exact lcClosed999n2
  · exact lcClosed1007n1
  · exact lcClosed1015n1
  · exact lcClosed1017n1
  · exact lcClosed1017n2
  · exact lcClosed1019n1
  · exact lcClosed1021n1
  · exact lcClosed1022n1
  · exact lcClosed1023n0

end PEqualNP.Outside.L_meta_61018

theorem PEqualNP.Outside.L_meta_61018 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7578934 : ℕ).testBit (5 * u.val + v.val)) C)) := by
  exact PEqualNP.Outside.L_meta_61018.fromRootCases PEqualNP.Outside.L_meta_61018.lcAllClosed
