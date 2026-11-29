import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_60947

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

def lcPin0 : Nat := ((((0x1 <<< 60) ||| 0x10101010101010) <<< 60) ||| 0xffffff)
def lcPin1 : Nat := ((((0x6 <<< 60) ||| 0x60606060606060) <<< 60) ||| 0xffff000000)
def lcPin2 : Nat := ((((0x18 <<< 60) ||| 0x181818181818180) <<< 60) ||| 0xffff0000000000)
def lcPin3 : Nat := ((((0xe0 <<< 60) ||| 0xe0e0e0e0e0e0e0f) <<< 60) ||| 0xf00000000000000)
def lcPin4 : Nat := ((((0xa <<< 60) ||| 0xa0a0a0a0a0a0af) <<< 60) ||| 0xf000000000000ff)
def lcPin5 : Nat := ((((0x21 <<< 60) ||| 0x212121212121210) <<< 60) ||| 0xff00ff000000)
def lcPin6 : Nat := ((((0x44 <<< 60) ||| 0x444444444444440) <<< 60) ||| 0xff00000000ff00)
def lcPin7 : Nat := ((((0x90 <<< 60) ||| 0x909090909090900) <<< 60) ||| 0xff00ff0000)

def lcPins : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]

def lcStock119 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6]
def lcStock123 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6]
def lcStock125 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6]
def lcStock126 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6]
def lcStock127 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6]
def lcStock183 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin7]
def lcStock187 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin7]
def lcStock189 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7]
def lcStock190 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7]
def lcStock191 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7]
def lcStock215 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin6, lcPin7]
def lcStock219 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin6, lcPin7]
def lcStock221 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7]
def lcStock222 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7]
def lcStock223 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7]
def lcStock231 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7]
def lcStock235 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin5, lcPin6, lcPin7]
def lcStock237 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7]
def lcStock238 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7]
def lcStock239 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7]
def lcStock247 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7]
def lcStock251 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]
def lcStock253 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]
def lcStock254 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]
def lcStock255 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]

def lcHardCases : List (List Nat × Nat) := [
  (lcStock119, 1), (lcStock119, 2), (lcStock119, 3), (lcStock119, 4),
  (lcStock123, 1), (lcStock123, 2), (lcStock123, 3), (lcStock123, 4),
  (lcStock125, 1), (lcStock125, 2), (lcStock125, 3), (lcStock125, 4),
  (lcStock126, 1), (lcStock126, 2), (lcStock126, 3), (lcStock126, 4),
  (lcStock127, 1), (lcStock127, 2), (lcStock127, 3),
  (lcStock183, 1), (lcStock183, 2), (lcStock183, 3), (lcStock183, 4),
  (lcStock187, 1), (lcStock187, 2), (lcStock187, 3), (lcStock187, 4),
  (lcStock189, 1), (lcStock189, 2), (lcStock189, 3), (lcStock189, 4),
  (lcStock190, 1), (lcStock190, 2), (lcStock190, 3), (lcStock190, 4),
  (lcStock191, 1), (lcStock191, 2), (lcStock191, 3),
  (lcStock215, 1), (lcStock215, 2), (lcStock215, 3), (lcStock215, 4),
  (lcStock219, 1), (lcStock219, 2), (lcStock219, 3), (lcStock219, 4),
  (lcStock221, 1), (lcStock221, 2), (lcStock221, 3), (lcStock221, 4),
  (lcStock222, 1), (lcStock222, 2), (lcStock222, 3), (lcStock222, 4),
  (lcStock223, 1), (lcStock223, 2), (lcStock223, 3),
  (lcStock231, 1), (lcStock231, 2), (lcStock231, 3), (lcStock231, 4),
  (lcStock235, 1), (lcStock235, 2), (lcStock235, 3), (lcStock235, 4),
  (lcStock237, 1), (lcStock237, 2), (lcStock237, 3), (lcStock237, 4),
  (lcStock238, 1), (lcStock238, 2), (lcStock238, 3), (lcStock238, 4),
  (lcStock239, 1), (lcStock239, 2), (lcStock239, 3),
  (lcStock247, 1), (lcStock247, 2), (lcStock247, 3),
  (lcStock251, 1), (lcStock251, 2), (lcStock251, 3),
  (lcStock253, 1), (lcStock253, 2), (lcStock253, 3),
  (lcStock254, 1), (lcStock254, 2), (lcStock254, 3),
  (lcStock255, 0), (lcStock255, 1), (lcStock255, 2)]

def lcCandidate (ws : List Nat) (t : Nat) : Bool :=
  decide (ws.length + t ≤ 10) && (lcCov 64 t ws == lcGoal 64)

def lcClassified (ws : List Nat) : Bool :=
  !ws.contains (lcGoal 64) && (List.range 10).all (fun t =>
    !lcCandidate ws t || lcHardCases.contains (ws,t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsClassified : lcPins.sublists.all lcClassified = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsComb
    (h : ∀ i ∈ lcHardCases, i.2 ≠ 0 → lcUFast 64 9 i.2 i.1 = false) :
    ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, t ≠ 0 → lcUFast 64 9 t ws = false := by
  intro ws hw t ht hpos
  have x := List.all_eq_true.mp lcRootsClassified ws hw
  change (!ws.contains (lcGoal 64) && (List.range 10).all _) = true at x
  obtain ⟨noGoal, xc⟩ := Bool.and_eq_true_iff.mp x
  have y := List.all_eq_true.mp xc t ht
  by_cases can : lcCandidate ws t = true
  · have yes : (ws,t) ∈ lcHardCases := by
      simpa only [can, Bool.not_true, Bool.false_or, List.contains_iff_mem] using y
    exact h (ws,t) yes hpos
  · have g : ws.contains (lcGoal 64) = false := by simpa using noGoal
    have cc : lcCandidate ws t = false := Bool.eq_false_iff.mpr can
    unfold lcCandidate at cc
    rw [lcUFast]
    simp only [g, Bool.false_or]
    cases hsize : decide (ws.length+t ≤ 10) <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packedLowerOf
    (noZero : ∀ {k : Nat} {ws : List Nat},
      LiveWord (lcMask 64) (lcGoal 64) k 0 ws.toFinset → ws.Sublist lcPins → k ≤ 9 → False)
    (sound : ∀ {k t : Nat} {ws : List Nat}, ws.Nodup →
      LiveWord (lcMask 64) (lcGoal 64) k t ws.toFinset → k ≤ 9 →
      lcUFast 64 9 t ws = true)
    (excluded : ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, t ≠ 0 → lcUFast 64 9 t ws = false) :
    Lower (lcMask 64) lcPins (lcGoal 64) 10 := by
  intro values built hit
  by_contra! short
  have masked : ∀ w ∈ lcPins, Masked (lcMask 64) w :=
    stockMaskedOfCheck (by decide +kernel)
  have proper : properWord (lcMask 64) (lcGoal 64) := by unfold properWord; decide +kernel
  obtain ⟨k,t,S,depth,live,pins⟩ := extractWordLive masked built hit proper
  let ws := lcPins.filter (fun w => decide (w ∈ S))
  have sub : ws.Sublist lcPins := List.filter_sublist
  have nd : ws.Nodup := sub.nodup (by decide +kernel : lcPins.Nodup)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hw => ⟨pins w hw, hw⟩⟩
  by_cases zero : t = 0
  · subst t
    exact noZero (eq.symm ▸ live) sub (by omega)
  have size := (liveWordSize live).1
  have possible := sound nd (eq.symm ▸ live) (by omega)
  have impossible := excluded ws (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) zero
  simp_all

def pairIndex (j : Fin 128) : Fin 128 :=
  Fin.ofNat 128 (if j.val < 64 then ([0, 2, 3, 5, 7, 9, 10, 12] : List Nat).getD (j.val / 8) 0
      else ([1, 4, 6, 8, 11, 13, 14, 15] : List Nat).getD ((j.val-64) % 8) 0)

def rawPromise : List (BitVec 16) := [15, 240, 3840, 61440, 4369, 8738, 17476, 34952]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerOnPairs (h : Lower (lcMask 64) lcPins (lcGoal 64) 10) :
    Lower (fullMask 16) (rawPromise.map BitVec.toNat) (5805 : BitVec 16).toNat 10 := by
  apply lowerRelabelMasked pairIndex h
  · decide +kernel
  · decide +kernel
  · apply suppliesOfCheck
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem promiseFromPairs (h : Lower (lcMask 64) lcPins (lcGoal 64) 10) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 9 ∧ PEqualNP.Represents.Represents
        (fun u v : Fin 4 => (5805 : ℕ).testBit (4 * u.val + v.val)) C := by
  apply promiseLower (n := 4) (m := 4) rawPromise (5805 : BitVec 16) _ _ _ (lowerOnPairs h) (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromRootCases (noZero : ∀ {k : Nat} {ws : List Nat}, LiveWord (lcMask 64) (lcGoal 64) k 0 ws.toFinset → ws.Sublist lcPins → k ≤ 9 → False) (closed : ∀ i ∈ lcHardCases, i.2 ≠ 0 → lcUFast 64 9 i.2 i.1 = false) : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (5805 : ℕ).testBit (4 * u.val + v.val)) C)) := by
  apply promiseFromPairs
  apply packedLowerOf noZero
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
theorem ec {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hs y h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem en {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := by simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq0 : lcUUnaryAt 64 8 1 lcStock119 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1 : lcUBinaryAt 64 8 1 lcStock119 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq2 : lcUBinaryAt 64 8 1 lcStock119 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq3 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: ((lcStock119.erase lcPin0).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq4 : lcUBinaryAt 64 8 1 lcStock119 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq5 : lcUBinaryAt 64 8 1 lcStock119 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq6 : lcUBinaryAt 64 8 1 lcStock119 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq7 : lcUAtom 64 8 1 lcStock119 lcPin0 = false := by
  apply lcUAtomSplit lcq0
  exact (ec (by decide +kernel) (ec lcq1 (ec lcq2 (ec lcq4 (ec lcq5 (ec lcq6 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq8 : lcUUnaryAt 64 8 1 lcStock119 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq9 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin1 :: ((lcStock119.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq10 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin2 :: ((lcStock119.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq11 : lcUBinaryAt 64 8 1 lcStock119 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq9, lcq10]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq12 : lcUBinaryAt 64 8 1 lcStock119 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq13 : lcUBinaryAt 64 8 1 lcStock119 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq14 : lcUBinaryAt 64 8 1 lcStock119 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq15 : lcUAtom 64 8 1 lcStock119 lcPin1 = false := by
  apply lcUAtomSplit lcq8
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq11 (ec lcq12 (ec lcq13 (ec lcq14 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq16 : lcUAtom 64 8 1 lcStock119 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq17 : lcUUnaryAt 64 8 1 lcStock119 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq18 : lcUBinaryAt 64 8 1 lcStock119 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq19 : lcUBinaryAt 64 8 1 lcStock119 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq20 : lcUBinaryAt 64 8 1 lcStock119 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq21 : lcUAtom 64 8 1 lcStock119 lcPin4 = false := by
  apply lcUAtomSplit lcq17
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq18 (ec (by decide +kernel) (ec lcq19 (ec lcq20 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq22 : lcUAtom 64 8 1 lcStock119 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq23 : lcUAtom 64 8 1 lcStock119 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed119n1 : lcUFast 64 9 1 lcStock119 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq7 (ec lcq15 (ec lcq16 (ec lcq21 (ec lcq22 (ec lcq23 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq24 : lcUUnaryAt 64 8 2 lcStock119 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq25 : lcUBinaryAt 64 8 2 lcStock119 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq26 : lcUBinaryAt 64 8 2 lcStock119 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq27 : lcUBinaryAt 64 8 2 lcStock119 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq28 : lcUBinaryAt 64 8 2 lcStock119 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq29 : lcUBinaryAt 64 8 2 lcStock119 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq30 : lcUAtom 64 8 2 lcStock119 lcPin0 = false := by
  apply lcUAtomSplit lcq24
  exact (ec (by decide +kernel) (ec lcq25 (ec lcq26 (ec lcq27 (ec lcq28 (ec lcq29 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq31 : lcUUnaryAt 64 8 2 lcStock119 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq32 : lcUBinaryAt 64 8 2 lcStock119 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq33 : lcUBinaryAt 64 8 2 lcStock119 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq34 : lcUBinaryAt 64 8 2 lcStock119 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq35 : lcUAtom 64 8 2 lcStock119 lcPin1 = false := by
  apply lcUAtomSplit lcq31
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq32 (ec (by decide +kernel) (ec lcq33 (ec lcq34 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq36 : lcUAtom 64 8 2 lcStock119 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq37 : lcUAtom 64 8 2 lcStock119 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq38 : lcUAtom 64 8 2 lcStock119 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq39 : lcUAtom 64 8 2 lcStock119 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed119n2 : lcUFast 64 9 2 lcStock119 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq30 (ec lcq35 (ec lcq36 (ec lcq37 (ec lcq38 (ec lcq39 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed119n3 : lcUFast 64 9 3 lcStock119 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed119n4 : lcUFast 64 9 4 lcStock119 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq40 : lcUUnaryAt 64 8 1 lcStock123 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq41 : lcUBinaryAt 64 8 1 lcStock123 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq42 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock123.erase lcPin0).erase lcPin3)) = false := by decide +kernel

def lcq43 : List Nat := [(lcPin0 ||| lcPin3), lcPin3, lcPin1, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq44 : lcUAtom 64 7 1 lcq43 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq45 : lcUAtom 64 7 1 lcq43 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq46 : lcUAtom 64 7 1 lcq43 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq47 : lcUAtom 64 7 1 lcq43 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq48 : lcUAtom 64 7 1 lcq43 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq49 : lcUAtom 64 7 1 lcq43 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq50 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq43 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq44 (ec lcq45 (ec lcq46 (ec lcq47 (ec lcq48 (ec lcq49 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq51 : lcUBinaryAt 64 8 1 lcStock123 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq42, lcq50]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq52 : lcUBinaryAt 64 8 1 lcStock123 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq53 : lcUBinaryAt 64 8 1 lcStock123 lcPin0 lcPin5 = false := by decide +kernel

def lcq54 : List Nat := [(lcPin0 ||| lcPin6), lcPin1, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq55 : lcUAtom 64 7 1 lcq54 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq56 : lcUUnaryAt 64 7 1 lcq54 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq57 : lcUBinaryAt 64 7 1 lcq54 lcPin1 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq58 : lcUBinaryAt 64 7 1 lcq54 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq59 : lcUBinaryAt 64 7 1 lcq54 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq60 : lcUBinaryAt 64 7 1 lcq54 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq61 : lcUAtom 64 7 1 lcq54 lcPin1 = false := by
  apply lcUAtomSplit lcq56
  exact (ec lcq57 (ec (by decide +kernel) (ec lcq58 (ec lcq59 (ec lcq60 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq62 : lcUAtom 64 7 1 lcq54 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq63 : lcUAtom 64 7 1 lcq54 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq64 : lcUAtom 64 7 1 lcq54 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq65 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: ((lcStock123.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq54 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq55 (ec lcq61 (ec lcq62 (ec lcq63 (ec lcq64 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq66 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: lcPin0 :: ((lcStock123.erase lcPin0).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq67 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: lcPin6 :: ((lcStock123.erase lcPin0).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq68 : lcUBinaryAt 64 8 1 lcStock123 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq65, lcq66, lcq67]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq69 : lcUAtom 64 8 1 lcStock123 lcPin0 = false := by
  apply lcUAtomSplit lcq40
  exact (ec (by decide +kernel) (ec lcq41 (ec lcq51 (ec lcq52 (ec lcq53 (ec lcq68 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq70 : lcUUnaryAt 64 8 1 lcStock123 lcPin1 = false := by decide +kernel

def lcq71 : List Nat := [(lcPin1 ||| lcPin3), lcPin3, lcPin0, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq72 : lcUAtom 64 7 1 lcq71 (lcPin1 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq73 : lcUAtom 64 7 1 lcq71 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq74 : lcUAtom 64 7 1 lcq71 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq75 : lcUAtom 64 7 1 lcq71 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq76 : lcUAtom 64 7 1 lcq71 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq77 : lcUAtom 64 7 1 lcq71 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq78 : lcUFast 64 8 1 ((lcPin1 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin1).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq71 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq72 (ec lcq73 (ec lcq74 (ec lcq75 (ec lcq76 (ec lcq77 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq79 : lcUBinaryAt 64 8 1 lcStock123 lcPin1 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq78]
  decide +kernel

def lcq80 : List Nat := [(lcPin1 ||| lcPin4), lcPin4, lcPin0, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq81 : lcUAtom 64 7 1 lcq80 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq82 : lcUAtom 64 7 1 lcq80 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq83 : lcUAtom 64 7 1 lcq80 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq84 : lcUAtom 64 7 1 lcq80 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq85 : lcUAtom 64 7 1 lcq80 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq86 : lcUAtom 64 7 1 lcq80 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq87 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: lcPin4 :: ((lcStock123.erase lcPin1).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq80 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq81 (ec lcq82 (ec lcq83 (ec lcq84 (ec lcq85 (ec lcq86 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq88 : lcUBinaryAt 64 8 1 lcStock123 lcPin1 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq87]
  decide +kernel

def lcq89 : List Nat := [(lcPin1 ||| lcPin5), lcPin0, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq90 : lcUAtom 64 7 1 lcq89 (lcPin1 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq91 : lcUUnaryAt 64 7 1 lcq89 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq92 : lcUBinaryAt 64 7 1 lcq89 lcPin0 (lcPin1 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq93 : lcUBinaryAt 64 7 1 lcq89 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq94 : lcUBinaryAt 64 7 1 lcq89 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq95 : lcUBinaryAt 64 7 1 lcq89 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq96 : lcUAtom 64 7 1 lcq89 lcPin0 = false := by
  apply lcUAtomSplit lcq91
  exact (ec lcq92 (ec (by decide +kernel) (ec lcq93 (ec lcq94 (ec lcq95 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq97 : lcUAtom 64 7 1 lcq89 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq98 : lcUAtom 64 7 1 lcq89 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq99 : lcUAtom 64 7 1 lcq89 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq100 : lcUFast 64 8 1 ((lcPin1 ||| lcPin5) :: ((lcStock123.erase lcPin1).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq89 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq90 (ec lcq96 (ec lcq97 (ec lcq98 (ec lcq99 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq101 : lcUFast 64 8 1 ((lcPin1 ||| lcPin5) :: lcPin1 :: ((lcStock123.erase lcPin1).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq102 : lcUFast 64 8 1 ((lcPin1 ||| lcPin5) :: lcPin5 :: ((lcStock123.erase lcPin1).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq103 : lcUBinaryAt 64 8 1 lcStock123 lcPin1 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq100, lcq101, lcq102]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq104 : lcUBinaryAt 64 8 1 lcStock123 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq105 : lcUAtom 64 8 1 lcStock123 lcPin1 = false := by
  apply lcUAtomSplit lcq70
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq79 (ec lcq88 (ec lcq103 (ec lcq104 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq106 : lcUAtom 64 8 1 lcStock123 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq107 : lcUUnaryAt 64 8 1 lcStock123 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq108 : lcUBinaryAt 64 8 1 lcStock123 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq109 : lcUFast 64 8 1 ((lcPin4 ||| lcPin5) :: lcPin4 :: ((lcStock123.erase lcPin4).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq110 : lcUBinaryAt 64 8 1 lcStock123 lcPin4 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq109]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq111 : lcUFast 64 8 1 ((lcPin4 ||| lcPin6) :: lcPin4 :: ((lcStock123.erase lcPin4).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq112 : lcUFast 64 8 1 ((lcPin4 ||| lcPin6) :: lcPin6 :: ((lcStock123.erase lcPin4).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq113 : lcUBinaryAt 64 8 1 lcStock123 lcPin4 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq111, lcq112]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq114 : lcUAtom 64 8 1 lcStock123 lcPin4 = false := by
  apply lcUAtomSplit lcq107
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq108 (ec (by decide +kernel) (ec lcq110 (ec lcq113 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq115 : lcUUnaryAt 64 8 1 lcStock123 lcPin5 = false := by decide +kernel

def lcq116 : List Nat := [(lcPin5 ||| lcPin3), lcPin3, lcPin0, lcPin1, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq117 : lcUAtom 64 7 1 lcq116 (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq118 : lcUAtom 64 7 1 lcq116 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq119 : lcUAtom 64 7 1 lcq116 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq120 : lcUAtom 64 7 1 lcq116 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq121 : lcUAtom 64 7 1 lcq116 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq122 : lcUAtom 64 7 1 lcq116 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq123 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq116 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq117 (ec lcq118 (ec lcq119 (ec lcq120 (ec lcq121 (ec lcq122 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq124 : lcUBinaryAt 64 8 1 lcStock123 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq123]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq125 : lcUBinaryAt 64 8 1 lcStock123 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq126 : lcUAtom 64 8 1 lcStock123 lcPin5 = false := by
  apply lcUAtomSplit lcq115
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq124 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq125 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq127 : lcUUnaryAt 64 8 1 lcStock123 lcPin6 = false := by decide +kernel

def lcq128 : List Nat := [(lcPin6 ||| lcPin3), lcPin3, lcPin0, lcPin1, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq129 : lcUAtom 64 7 1 lcq128 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq130 : lcUAtom 64 7 1 lcq128 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq131 : lcUAtom 64 7 1 lcq128 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq132 : lcUAtom 64 7 1 lcq128 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq133 : lcUAtom 64 7 1 lcq128 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq134 : lcUAtom 64 7 1 lcq128 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq135 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin6).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq128 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq129 (ec lcq130 (ec lcq131 (ec lcq132 (ec lcq133 (ec lcq134 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq136 : lcUBinaryAt 64 8 1 lcStock123 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq135]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq137 : lcUAtom 64 8 1 lcStock123 lcPin6 = false := by
  apply lcUAtomSplit lcq127
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq136 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed123n1 : lcUFast 64 9 1 lcStock123 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq69 (ec lcq105 (ec lcq106 (ec lcq114 (ec lcq126 (ec lcq137 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq138 : lcUUnaryAt 64 8 2 lcStock123 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq139 : lcUBinaryAt 64 8 2 lcStock123 lcPin0 lcPin1 = false := by decide +kernel

def lcq140 : List Nat := [(lcPin0 ||| lcPin3), lcPin3, lcPin1, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq141 : lcUAtom 64 7 2 lcq140 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq142 : lcUAtom 64 7 2 lcq140 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq143 : lcUAtom 64 7 2 lcq140 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq144 : lcUAtom 64 7 2 lcq140 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq145 : lcUAtom 64 7 2 lcq140 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq146 : lcUAtom 64 7 2 lcq140 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq147 : lcUFast 64 8 2 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq140 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq141 (ec lcq142 (ec lcq143 (ec lcq144 (ec lcq145 (ec lcq146 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq148 : lcUBinaryAt 64 8 2 lcStock123 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq147]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq149 : lcUBinaryAt 64 8 2 lcStock123 lcPin0 lcPin4 = false := by decide +kernel

def lcq150 : List Nat := [(lcPin0 ||| lcPin6), lcPin1, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq151 : lcUAtom 64 7 2 lcq150 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq152 : lcUAtom 64 7 2 lcq150 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq153 : lcUAtom 64 7 2 lcq150 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq154 : lcUAtom 64 7 2 lcq150 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq155 : lcUAtom 64 7 2 lcq150 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq156 : lcUFast 64 8 2 ((lcPin0 ||| lcPin6) :: ((lcStock123.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 64 8 2 lcq150 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq151 (ec lcq152 (ec lcq153 (ec lcq154 (ec lcq155 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq157 : lcUBinaryAt 64 8 2 lcStock123 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq156]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq158 : lcUAtom 64 8 2 lcStock123 lcPin0 = false := by
  apply lcUAtomSplit lcq138
  exact (ec (by decide +kernel) (ec lcq139 (ec lcq148 (ec lcq149 (ec (by decide +kernel) (ec lcq157 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq159 : lcUUnaryAt 64 8 2 lcStock123 lcPin1 = false := by decide +kernel

def lcq160 : List Nat := [(lcPin1 ||| lcPin3), lcPin3, lcPin0, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq161 : lcUAtom 64 7 2 lcq160 (lcPin1 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq162 : lcUAtom 64 7 2 lcq160 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq163 : lcUAtom 64 7 2 lcq160 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq164 : lcUAtom 64 7 2 lcq160 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq165 : lcUAtom 64 7 2 lcq160 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq166 : lcUAtom 64 7 2 lcq160 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq167 : lcUFast 64 8 2 ((lcPin1 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin1).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq160 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq161 (ec lcq162 (ec lcq163 (ec lcq164 (ec lcq165 (ec lcq166 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq168 : lcUBinaryAt 64 8 2 lcStock123 lcPin1 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq167]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq169 : lcUBinaryAt 64 8 2 lcStock123 lcPin1 lcPin4 = false := by decide +kernel

def lcq170 : List Nat := [(lcPin1 ||| lcPin5), lcPin0, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq171 : lcUAtom 64 7 2 lcq170 (lcPin1 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq172 : lcUAtom 64 7 2 lcq170 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq173 : lcUAtom 64 7 2 lcq170 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq174 : lcUAtom 64 7 2 lcq170 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq175 : lcUAtom 64 7 2 lcq170 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq176 : lcUFast 64 8 2 ((lcPin1 ||| lcPin5) :: ((lcStock123.erase lcPin1).erase lcPin5)) = false := by
  change lcUFast 64 8 2 lcq170 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq171 (ec lcq172 (ec lcq173 (ec lcq174 (ec lcq175 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq177 : lcUBinaryAt 64 8 2 lcStock123 lcPin1 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq176]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq178 : lcUAtom 64 8 2 lcStock123 lcPin1 = false := by
  apply lcUAtomSplit lcq159
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq168 (ec lcq169 (ec lcq177 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq179 : lcUAtom 64 8 2 lcStock123 lcPin3 = false := by decide +kernel

def lcq180 : List Nat := [(lcPin4 ^^^ lcMask 64), lcPin0, lcPin1, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq181 : lcUAtom 64 7 1 lcq180 (lcPin4 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq182 : lcUAtom 64 7 1 lcq180 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq183 : lcUAtom 64 7 1 lcq180 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq184 : lcUAtom 64 7 1 lcq180 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq185 : lcUAtom 64 7 1 lcq180 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq186 : lcUAtom 64 7 1 lcq180 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq187 : lcUFast 64 8 1 ((lcPin4 ^^^ lcMask 64) :: (lcStock123.erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq180 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq181 (ec lcq182 (ec lcq183 (ec lcq184 (ec lcq185 (ec lcq186 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq188 : lcUUnaryAt 64 8 2 lcStock123 lcPin4 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq187]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq189 : lcUBinaryAt 64 8 2 lcStock123 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq190 : lcUBinaryAt 64 8 2 lcStock123 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq191 : lcUAtom 64 8 2 lcStock123 lcPin4 = false := by
  apply lcUAtomSplit lcq188
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq189 (ec lcq190 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq192 : lcUUnaryAt 64 8 2 lcStock123 lcPin5 = false := by decide +kernel

def lcq193 : List Nat := [(lcPin5 ||| lcPin3), lcPin3, lcPin0, lcPin1, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq194 : lcUAtom 64 7 2 lcq193 (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq195 : lcUAtom 64 7 2 lcq193 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq196 : lcUAtom 64 7 2 lcq193 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq197 : lcUAtom 64 7 2 lcq193 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq198 : lcUAtom 64 7 2 lcq193 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq199 : lcUAtom 64 7 2 lcq193 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq200 : lcUFast 64 8 2 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock123.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq193 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq194 (ec lcq195 (ec lcq196 (ec lcq197 (ec lcq198 (ec lcq199 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq201 : lcUBinaryAt 64 8 2 lcStock123 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq200]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq202 : lcUBinaryAt 64 8 2 lcStock123 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq203 : lcUAtom 64 8 2 lcStock123 lcPin5 = false := by
  apply lcUAtomSplit lcq192
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq201 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq202 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq204 : lcUUnaryAt 64 8 2 lcStock123 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq205 : lcUBinaryAt 64 8 2 lcStock123 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq206 : lcUAtom 64 8 2 lcStock123 lcPin6 = false := by
  apply lcUAtomSplit lcq204
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq205 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed123n2 : lcUFast 64 9 2 lcStock123 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq158 (ec lcq178 (ec lcq179 (ec lcq191 (ec lcq203 (ec lcq206 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq207 : lcUAtom 64 8 3 lcStock123 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq208 : lcUAtom 64 8 3 lcStock123 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq209 : lcUAtom 64 8 3 lcStock123 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq210 : lcUAtom 64 8 3 lcStock123 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq211 : lcUAtom 64 8 3 lcStock123 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq212 : lcUAtom 64 8 3 lcStock123 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed123n3 : lcUFast 64 9 3 lcStock123 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq207 (ec lcq208 (ec lcq209 (ec lcq210 (ec lcq211 (ec lcq212 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed123n4 : lcUFast 64 9 4 lcStock123 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq213 : lcUUnaryAt 64 8 1 lcStock125 lcPin0 = false := by decide +kernel

def lcq214 : List Nat := [(lcPin0 ||| lcPin2), lcPin0, lcPin3, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq215 : lcUAtom 64 7 1 lcq214 (lcPin0 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq216 : lcUAtom 64 7 1 lcq214 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq217 : lcUAtom 64 7 1 lcq214 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq218 : lcUAtom 64 7 1 lcq214 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq219 : lcUAtom 64 7 1 lcq214 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq220 : lcUAtom 64 7 1 lcq214 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq221 : lcUFast 64 8 1 ((lcPin0 ||| lcPin2) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq214 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq215 (ec lcq216 (ec lcq217 (ec lcq218 (ec lcq219 (ec lcq220 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq222 : lcUBinaryAt 64 8 1 lcStock125 lcPin0 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq221]
  decide +kernel

def lcq223 : List Nat := [(lcPin0 ||| lcPin3), lcPin0, lcPin2, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq224 : lcUAtom 64 7 1 lcq223 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq225 : lcUAtom 64 7 1 lcq223 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq226 : lcUAtom 64 7 1 lcq223 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq227 : lcUAtom 64 7 1 lcq223 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq228 : lcUAtom 64 7 1 lcq223 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq229 : lcUAtom 64 7 1 lcq223 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq230 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq223 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq224 (ec lcq225 (ec lcq226 (ec lcq227 (ec lcq228 (ec lcq229 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq231 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock125.erase lcPin0).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq232 : lcUBinaryAt 64 8 1 lcStock125 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq230, lcq231]
  decide +kernel

def lcq233 : List Nat := [(lcPin0 ||| lcPin4), lcPin0, lcPin2, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq234 : lcUAtom 64 7 1 lcq233 (lcPin0 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq235 : lcUAtom 64 7 1 lcq233 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq236 : lcUAtom 64 7 1 lcq233 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq237 : lcUAtom 64 7 1 lcq233 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq238 : lcUAtom 64 7 1 lcq233 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq239 : lcUAtom 64 7 1 lcq233 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq240 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq233 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq234 (ec lcq235 (ec lcq236 (ec lcq237 (ec lcq238 (ec lcq239 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq241 : lcUBinaryAt 64 8 1 lcStock125 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq240]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq242 : lcUBinaryAt 64 8 1 lcStock125 lcPin0 lcPin5 = false := by decide +kernel

def lcq243 : List Nat := [(lcPin0 ||| lcPin6), lcPin0, lcPin2, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq244 : lcUAtom 64 7 1 lcq243 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq245 : lcUAtom 64 7 1 lcq243 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq246 : lcUAtom 64 7 1 lcq243 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq247 : lcUAtom 64 7 1 lcq243 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq248 : lcUAtom 64 7 1 lcq243 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq249 : lcUAtom 64 7 1 lcq243 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq250 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq243 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq244 (ec lcq245 (ec lcq246 (ec lcq247 (ec lcq248 (ec lcq249 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq251 : lcUBinaryAt 64 8 1 lcStock125 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq250]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq252 : lcUAtom 64 8 1 lcStock125 lcPin0 = false := by
  apply lcUAtomSplit lcq213
  exact (ec (by decide +kernel) (ec lcq222 (ec lcq232 (ec lcq241 (ec lcq242 (ec lcq251 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq253 : lcUUnaryAt 64 8 1 lcStock125 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq254 : lcUBinaryAt 64 8 1 lcStock125 lcPin2 lcPin3 = false := by decide +kernel

def lcq255 : List Nat := [(lcPin2 ||| lcPin5), lcPin5, lcPin0, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq256 : lcUAtom 64 7 1 lcq255 (lcPin2 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq257 : lcUAtom 64 7 1 lcq255 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq258 : lcUAtom 64 7 1 lcq255 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq259 : lcUAtom 64 7 1 lcq255 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq260 : lcUAtom 64 7 1 lcq255 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq261 : lcUAtom 64 7 1 lcq255 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq262 : lcUFast 64 8 1 ((lcPin2 ||| lcPin5) :: lcPin5 :: ((lcStock125.erase lcPin2).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq255 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq256 (ec lcq257 (ec lcq258 (ec lcq259 (ec lcq260 (ec lcq261 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq263 : lcUBinaryAt 64 8 1 lcStock125 lcPin2 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq262]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq264 : lcUBinaryAt 64 8 1 lcStock125 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq265 : lcUAtom 64 8 1 lcStock125 lcPin2 = false := by
  apply lcUAtomSplit lcq253
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq254 (ec (by decide +kernel) (ec lcq263 (ec lcq264 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq266 : lcUAtom 64 8 1 lcStock125 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq267 : lcUUnaryAt 64 8 1 lcStock125 lcPin4 = false := by decide +kernel

def lcq268 : List Nat := [(lcPin4 ||| lcPin2), lcPin0, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq269 : lcUAtom 64 7 1 lcq268 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq270 : lcUUnaryAt 64 7 1 lcq268 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq271 : lcUBinaryAt 64 7 1 lcq268 lcPin0 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq272 : lcUBinaryAt 64 7 1 lcq268 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq273 : lcUBinaryAt 64 7 1 lcq268 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq274 : lcUBinaryAt 64 7 1 lcq268 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq275 : lcUAtom 64 7 1 lcq268 lcPin0 = false := by
  apply lcUAtomSplit lcq270
  exact (ec lcq271 (ec (by decide +kernel) (ec lcq272 (ec lcq273 (ec lcq274 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq276 : lcUAtom 64 7 1 lcq268 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq277 : lcUAtom 64 7 1 lcq268 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq278 : lcUAtom 64 7 1 lcq268 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq279 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: ((lcStock125.erase lcPin4).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq268 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq269 (ec lcq275 (ec lcq276 (ec lcq277 (ec lcq278 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq280 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: lcPin2 :: ((lcStock125.erase lcPin4).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq281 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: lcPin4 :: ((lcStock125.erase lcPin4).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq282 : lcUBinaryAt 64 8 1 lcStock125 lcPin4 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq279, lcq280, lcq281]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq283 : lcUBinaryAt 64 8 1 lcStock125 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq284 : lcUFast 64 8 1 ((lcPin4 ||| lcPin5) :: lcPin5 :: ((lcStock125.erase lcPin4).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq285 : lcUBinaryAt 64 8 1 lcStock125 lcPin4 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq284]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq286 : lcUBinaryAt 64 8 1 lcStock125 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq287 : lcUAtom 64 8 1 lcStock125 lcPin4 = false := by
  apply lcUAtomSplit lcq267
  exact (ec (by decide +kernel) (ec lcq282 (ec lcq283 (ec (by decide +kernel) (ec lcq285 (ec lcq286 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq288 : lcUUnaryAt 64 8 1 lcStock125 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq289 : lcUBinaryAt 64 8 1 lcStock125 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq290 : lcUFast 64 8 1 ((lcPin5 ||| lcPin6) :: lcPin5 :: ((lcStock125.erase lcPin5).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq291 : lcUFast 64 8 1 ((lcPin5 ||| lcPin6) :: lcPin6 :: ((lcStock125.erase lcPin5).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq292 : lcUBinaryAt 64 8 1 lcStock125 lcPin5 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq290, lcq291]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq293 : lcUAtom 64 8 1 lcStock125 lcPin5 = false := by
  apply lcUAtomSplit lcq288
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq289 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq292 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq294 : lcUUnaryAt 64 8 1 lcStock125 lcPin6 = false := by decide +kernel

def lcq295 : List Nat := [(lcPin6 ||| lcPin3), lcPin0, lcPin2, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq296 : lcUAtom 64 7 1 lcq295 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq297 : lcUUnaryAt 64 7 1 lcq295 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq298 : lcUBinaryAt 64 7 1 lcq295 lcPin0 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq299 : lcUBinaryAt 64 7 1 lcq295 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq300 : lcUBinaryAt 64 7 1 lcq295 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq301 : lcUBinaryAt 64 7 1 lcq295 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq302 : lcUAtom 64 7 1 lcq295 lcPin0 = false := by
  apply lcUAtomSplit lcq297
  exact (ec lcq298 (ec (by decide +kernel) (ec lcq299 (ec lcq300 (ec lcq301 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq303 : lcUAtom 64 7 1 lcq295 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq304 : lcUAtom 64 7 1 lcq295 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq305 : lcUAtom 64 7 1 lcq295 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq306 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: ((lcStock125.erase lcPin6).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq295 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq296 (ec lcq302 (ec lcq303 (ec lcq304 (ec lcq305 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq307 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: lcPin6 :: ((lcStock125.erase lcPin6).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq308 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: lcPin3 :: ((lcStock125.erase lcPin6).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq309 : lcUBinaryAt 64 8 1 lcStock125 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq306, lcq307, lcq308]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq310 : lcUAtom 64 8 1 lcStock125 lcPin6 = false := by
  apply lcUAtomSplit lcq294
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq309 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed125n1 : lcUFast 64 9 1 lcStock125 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq252 (ec lcq265 (ec lcq266 (ec lcq287 (ec lcq293 (ec lcq310 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq311 : lcUUnaryAt 64 8 2 lcStock125 lcPin0 = false := by decide +kernel

def lcq312 : List Nat := [(lcPin0 ||| lcPin2), lcPin0, lcPin3, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq313 : lcUAtom 64 7 2 lcq312 (lcPin0 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq314 : lcUAtom 64 7 2 lcq312 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq315 : lcUAtom 64 7 2 lcq312 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq316 : lcUAtom 64 7 2 lcq312 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq317 : lcUAtom 64 7 2 lcq312 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq318 : lcUAtom 64 7 2 lcq312 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq319 : lcUFast 64 8 2 ((lcPin0 ||| lcPin2) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin2)) = false := by
  change lcUFast 64 8 2 lcq312 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq313 (ec lcq314 (ec lcq315 (ec lcq316 (ec lcq317 (ec lcq318 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq320 : lcUBinaryAt 64 8 2 lcStock125 lcPin0 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq319]
  decide +kernel

def lcq321 : List Nat := [(lcPin0 ||| lcPin3), lcPin0, lcPin2, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq322 : lcUAtom 64 7 2 lcq321 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq323 : lcUAtom 64 7 2 lcq321 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq324 : lcUAtom 64 7 2 lcq321 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq325 : lcUAtom 64 7 2 lcq321 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq326 : lcUAtom 64 7 2 lcq321 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq327 : lcUAtom 64 7 2 lcq321 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq328 : lcUFast 64 8 2 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq321 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq322 (ec lcq323 (ec lcq324 (ec lcq325 (ec lcq326 (ec lcq327 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq329 : lcUBinaryAt 64 8 2 lcStock125 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq328]
  decide +kernel

def lcq330 : List Nat := [(lcPin0 ||| lcPin4), lcPin0, lcPin2, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq331 : lcUAtom 64 7 2 lcq330 (lcPin0 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq332 : lcUAtom 64 7 2 lcq330 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq333 : lcUAtom 64 7 2 lcq330 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq334 : lcUAtom 64 7 2 lcq330 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq335 : lcUAtom 64 7 2 lcq330 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq336 : lcUAtom 64 7 2 lcq330 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq337 : lcUFast 64 8 2 ((lcPin0 ||| lcPin4) :: lcPin0 :: ((lcStock125.erase lcPin0).erase lcPin4)) = false := by
  change lcUFast 64 8 2 lcq330 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq331 (ec lcq332 (ec lcq333 (ec lcq334 (ec lcq335 (ec lcq336 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq338 : lcUBinaryAt 64 8 2 lcStock125 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq337]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq339 : lcUBinaryAt 64 8 2 lcStock125 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq340 : lcUAtom 64 8 2 lcStock125 lcPin0 = false := by
  apply lcUAtomSplit lcq311
  exact (ec (by decide +kernel) (ec lcq320 (ec lcq329 (ec lcq338 (ec (by decide +kernel) (ec lcq339 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq341 : lcUAtom 64 8 2 lcStock125 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq342 : lcUAtom 64 8 2 lcStock125 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq343 : lcUUnaryAt 64 8 2 lcStock125 lcPin4 = false := by decide +kernel

def lcq344 : List Nat := [(lcPin4 ||| lcPin2), lcPin0, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq345 : lcUAtom 64 7 2 lcq344 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq346 : lcUUnaryAt 64 7 2 lcq344 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq347 : lcUBinaryAt 64 7 2 lcq344 lcPin0 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq348 : lcUBinaryAt 64 7 2 lcq344 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq349 : lcUBinaryAt 64 7 2 lcq344 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq350 : lcUAtom 64 7 2 lcq344 lcPin0 = false := by
  apply lcUAtomSplit lcq346
  exact (ec lcq347 (ec (by decide +kernel) (ec lcq348 (ec (by decide +kernel) (ec lcq349 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq351 : lcUAtom 64 7 2 lcq344 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq352 : lcUAtom 64 7 2 lcq344 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq353 : lcUAtom 64 7 2 lcq344 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq354 : lcUFast 64 8 2 ((lcPin4 ||| lcPin2) :: ((lcStock125.erase lcPin4).erase lcPin2)) = false := by
  change lcUFast 64 8 2 lcq344 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq345 (ec lcq350 (ec lcq351 (ec lcq352 (ec lcq353 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq355 : lcUBinaryAt 64 8 2 lcStock125 lcPin4 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq354]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq356 : lcUBinaryAt 64 8 2 lcStock125 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq357 : lcUBinaryAt 64 8 2 lcStock125 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq358 : lcUAtom 64 8 2 lcStock125 lcPin4 = false := by
  apply lcUAtomSplit lcq343
  exact (ec (by decide +kernel) (ec lcq355 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq356 (ec lcq357 en))))))


def lcq359 : List Nat := [(lcPin5 ^^^ lcMask 64), lcPin0, lcPin2, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq360 : lcUAtom 64 7 1 lcq359 (lcPin5 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq361 : lcUAtom 64 7 1 lcq359 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq362 : lcUAtom 64 7 1 lcq359 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq363 : lcUAtom 64 7 1 lcq359 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq364 : lcUAtom 64 7 1 lcq359 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq365 : lcUAtom 64 7 1 lcq359 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq366 : lcUFast 64 8 1 ((lcPin5 ^^^ lcMask 64) :: (lcStock125.erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq359 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq360 (ec lcq361 (ec lcq362 (ec lcq363 (ec lcq364 (ec lcq365 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq367 : lcUUnaryAt 64 8 2 lcStock125 lcPin5 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq366]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq368 : lcUBinaryAt 64 8 2 lcStock125 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq369 : lcUBinaryAt 64 8 2 lcStock125 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq370 : lcUAtom 64 8 2 lcStock125 lcPin5 = false := by
  apply lcUAtomSplit lcq367
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq368 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq369 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq371 : lcUUnaryAt 64 8 2 lcStock125 lcPin6 = false := by decide +kernel

def lcq372 : List Nat := [(lcPin6 ||| lcPin3), lcPin0, lcPin2, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq373 : lcUAtom 64 7 2 lcq372 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq374 : lcUAtom 64 7 2 lcq372 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq375 : lcUAtom 64 7 2 lcq372 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq376 : lcUAtom 64 7 2 lcq372 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq377 : lcUAtom 64 7 2 lcq372 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq378 : lcUFast 64 8 2 ((lcPin6 ||| lcPin3) :: ((lcStock125.erase lcPin6).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq372 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq373 (ec lcq374 (ec lcq375 (ec lcq376 (ec lcq377 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq379 : lcUBinaryAt 64 8 2 lcStock125 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq378]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq380 : lcUAtom 64 8 2 lcStock125 lcPin6 = false := by
  apply lcUAtomSplit lcq371
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq379 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed125n2 : lcUFast 64 9 2 lcStock125 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq340 (ec lcq341 (ec lcq342 (ec lcq358 (ec lcq370 (ec lcq380 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq381 : lcUAtom 64 8 3 lcStock125 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq382 : lcUAtom 64 8 3 lcStock125 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq383 : lcUAtom 64 8 3 lcStock125 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq384 : lcUAtom 64 8 3 lcStock125 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq385 : lcUAtom 64 8 3 lcStock125 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq386 : lcUAtom 64 8 3 lcStock125 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed125n3 : lcUFast 64 9 3 lcStock125 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq381 (ec lcq382 (ec lcq383 (ec lcq384 (ec lcq385 (ec lcq386 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed125n4 : lcUFast 64 9 4 lcStock125 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq387 : lcUUnaryAt 64 8 1 lcStock126 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq388 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin1 :: ((lcStock126.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq389 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin2 :: ((lcStock126.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq390 : lcUBinaryAt 64 8 1 lcStock126 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq388, lcq389]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq391 : lcUBinaryAt 64 8 1 lcStock126 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq392 : lcUBinaryAt 64 8 1 lcStock126 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq393 : lcUBinaryAt 64 8 1 lcStock126 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq394 : lcUBinaryAt 64 8 1 lcStock126 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq395 : lcUAtom 64 8 1 lcStock126 lcPin1 = false := by
  apply lcUAtomSplit lcq387
  exact (ec (by decide +kernel) (ec lcq390 (ec lcq391 (ec lcq392 (ec lcq393 (ec lcq394 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq396 : lcUUnaryAt 64 8 1 lcStock126 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq397 : lcUBinaryAt 64 8 1 lcStock126 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq398 : lcUBinaryAt 64 8 1 lcStock126 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq399 : lcUBinaryAt 64 8 1 lcStock126 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq400 : lcUAtom 64 8 1 lcStock126 lcPin2 = false := by
  apply lcUAtomSplit lcq396
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq397 (ec (by decide +kernel) (ec lcq398 (ec lcq399 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq401 : lcUAtom 64 8 1 lcStock126 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq402 : lcUUnaryAt 64 8 1 lcStock126 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq403 : lcUBinaryAt 64 8 1 lcStock126 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq404 : lcUBinaryAt 64 8 1 lcStock126 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq405 : lcUBinaryAt 64 8 1 lcStock126 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq406 : lcUBinaryAt 64 8 1 lcStock126 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq407 : lcUAtom 64 8 1 lcStock126 lcPin4 = false := by
  apply lcUAtomSplit lcq402
  exact (ec (by decide +kernel) (ec lcq403 (ec lcq404 (ec (by decide +kernel) (ec lcq405 (ec lcq406 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq408 : lcUUnaryAt 64 8 1 lcStock126 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq409 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock126.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq410 : lcUBinaryAt 64 8 1 lcStock126 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq409]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq411 : lcUBinaryAt 64 8 1 lcStock126 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq412 : lcUAtom 64 8 1 lcStock126 lcPin5 = false := by
  apply lcUAtomSplit lcq408
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq410 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq411 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq413 : lcUAtom 64 8 1 lcStock126 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed126n1 : lcUFast 64 9 1 lcStock126 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq395 (ec lcq400 (ec lcq401 (ec lcq407 (ec lcq412 (ec lcq413 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq414 : lcUUnaryAt 64 8 2 lcStock126 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq415 : lcUBinaryAt 64 8 2 lcStock126 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq416 : lcUBinaryAt 64 8 2 lcStock126 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq417 : lcUBinaryAt 64 8 2 lcStock126 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq418 : lcUAtom 64 8 2 lcStock126 lcPin1 = false := by
  apply lcUAtomSplit lcq414
  exact (ec (by decide +kernel) (ec lcq415 (ec lcq416 (ec (by decide +kernel) (ec lcq417 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq419 : lcUAtom 64 8 2 lcStock126 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq420 : lcUAtom 64 8 2 lcStock126 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq421 : lcUUnaryAt 64 8 2 lcStock126 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq422 : lcUBinaryAt 64 8 2 lcStock126 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq423 : lcUBinaryAt 64 8 2 lcStock126 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq424 : lcUBinaryAt 64 8 2 lcStock126 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq425 : lcUBinaryAt 64 8 2 lcStock126 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq426 : lcUAtom 64 8 2 lcStock126 lcPin4 = false := by
  apply lcUAtomSplit lcq421
  exact (ec (by decide +kernel) (ec lcq422 (ec lcq423 (ec (by decide +kernel) (ec lcq424 (ec lcq425 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq427 : lcUUnaryAt 64 8 2 lcStock126 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq428 : lcUBinaryAt 64 8 2 lcStock126 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq429 : lcUBinaryAt 64 8 2 lcStock126 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq430 : lcUAtom 64 8 2 lcStock126 lcPin5 = false := by
  apply lcUAtomSplit lcq427
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq428 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq429 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq431 : lcUAtom 64 8 2 lcStock126 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed126n2 : lcUFast 64 9 2 lcStock126 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq418 (ec lcq419 (ec lcq420 (ec lcq426 (ec lcq430 (ec lcq431 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed126n3 : lcUFast 64 9 3 lcStock126 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed126n4 : lcUFast 64 9 4 lcStock126 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq432 : lcUUnaryAt 64 8 1 lcStock127 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq433 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq434 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq435 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq436 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: ((lcStock127.erase lcPin0).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq437 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq436]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq438 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq439 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: ((lcStock127.erase lcPin0).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq440 : lcUBinaryAt 64 8 1 lcStock127 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq439]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq441 : lcUAtom 64 8 1 lcStock127 lcPin0 = false := by
  apply lcUAtomSplit lcq432
  exact (ec (by decide +kernel) (ec lcq433 (ec lcq434 (ec lcq435 (ec lcq437 (ec lcq438 (ec lcq440 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq442 : lcUUnaryAt 64 8 1 lcStock127 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq443 : lcUBinaryAt 64 8 1 lcStock127 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq444 : lcUBinaryAt 64 8 1 lcStock127 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq445 : lcUBinaryAt 64 8 1 lcStock127 lcPin1 lcPin4 = false := by decide +kernel

def lcq446 : List Nat := [(lcPin1 ||| lcPin5), lcPin0, lcPin2, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq447 : lcUAtom 64 7 1 lcq446 (lcPin1 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq448 : lcUAtom 64 7 1 lcq446 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq449 : lcUAtom 64 7 1 lcq446 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq450 : lcUAtom 64 7 1 lcq446 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq451 : lcUAtom 64 7 1 lcq446 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq452 : lcUAtom 64 7 1 lcq446 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq453 : lcUFast 64 8 1 ((lcPin1 ||| lcPin5) :: ((lcStock127.erase lcPin1).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq446 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq447 (ec lcq448 (ec lcq449 (ec lcq450 (ec lcq451 (ec lcq452 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq454 : lcUBinaryAt 64 8 1 lcStock127 lcPin1 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq453]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq455 : lcUBinaryAt 64 8 1 lcStock127 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq456 : lcUAtom 64 8 1 lcStock127 lcPin1 = false := by
  apply lcUAtomSplit lcq442
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq443 (ec lcq444 (ec lcq445 (ec lcq454 (ec lcq455 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq457 : lcUAtom 64 8 1 lcStock127 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq458 : lcUAtom 64 8 1 lcStock127 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq459 : lcUUnaryAt 64 8 1 lcStock127 lcPin4 = false := by decide +kernel

def lcq460 : List Nat := [(lcPin4 ||| lcPin2), lcPin0, lcPin1, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq461 : lcUAtom 64 7 1 lcq460 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq462 : lcUAtom 64 7 1 lcq460 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq463 : lcUAtom 64 7 1 lcq460 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq464 : lcUAtom 64 7 1 lcq460 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq465 : lcUAtom 64 7 1 lcq460 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq466 : lcUAtom 64 7 1 lcq460 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq467 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: ((lcStock127.erase lcPin4).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq460 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq461 (ec lcq462 (ec lcq463 (ec lcq464 (ec lcq465 (ec lcq466 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq468 : lcUBinaryAt 64 8 1 lcStock127 lcPin4 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq467]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq469 : lcUBinaryAt 64 8 1 lcStock127 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq470 : lcUBinaryAt 64 8 1 lcStock127 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq471 : lcUBinaryAt 64 8 1 lcStock127 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq472 : lcUAtom 64 8 1 lcStock127 lcPin4 = false := by
  apply lcUAtomSplit lcq459
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq468 (ec lcq469 (ec (by decide +kernel) (ec lcq470 (ec lcq471 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq473 : lcUUnaryAt 64 8 1 lcStock127 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq474 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock127.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq475 : lcUBinaryAt 64 8 1 lcStock127 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq474]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq476 : lcUBinaryAt 64 8 1 lcStock127 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq477 : lcUAtom 64 8 1 lcStock127 lcPin5 = false := by
  apply lcUAtomSplit lcq473
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq475 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq476 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq478 : lcUUnaryAt 64 8 1 lcStock127 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq479 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: ((lcStock127.erase lcPin6).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq480 : lcUBinaryAt 64 8 1 lcStock127 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq479]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq481 : lcUAtom 64 8 1 lcStock127 lcPin6 = false := by
  apply lcUAtomSplit lcq478
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq480 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed127n1 : lcUFast 64 9 1 lcStock127 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq441 (ec lcq456 (ec lcq457 (ec lcq458 (ec lcq472 (ec lcq477 (ec lcq481 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq482 : lcUAtom 64 8 2 lcStock127 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq483 : lcUAtom 64 8 2 lcStock127 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq484 : lcUAtom 64 8 2 lcStock127 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq485 : lcUAtom 64 8 2 lcStock127 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq486 : lcUAtom 64 8 2 lcStock127 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq487 : lcUAtom 64 8 2 lcStock127 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq488 : lcUAtom 64 8 2 lcStock127 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed127n2 : lcUFast 64 9 2 lcStock127 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq482 (ec lcq483 (ec lcq484 (ec lcq485 (ec lcq486 (ec lcq487 (ec lcq488 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed127n3 : lcUFast 64 9 3 lcStock127 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq489 : lcUUnaryAt 64 8 1 lcStock183 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq490 : lcUBinaryAt 64 8 1 lcStock183 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq491 : lcUBinaryAt 64 8 1 lcStock183 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq492 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: ((lcStock183.erase lcPin0).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq493 : lcUBinaryAt 64 8 1 lcStock183 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq492]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq494 : lcUBinaryAt 64 8 1 lcStock183 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq495 : lcUBinaryAt 64 8 1 lcStock183 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq496 : lcUAtom 64 8 1 lcStock183 lcPin0 = false := by
  apply lcUAtomSplit lcq489
  exact (ec (by decide +kernel) (ec lcq490 (ec lcq491 (ec lcq493 (ec lcq494 (ec lcq495 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq497 : lcUUnaryAt 64 8 1 lcStock183 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq498 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin1 :: ((lcStock183.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq499 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin2 :: ((lcStock183.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq500 : lcUBinaryAt 64 8 1 lcStock183 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq498, lcq499]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq501 : lcUBinaryAt 64 8 1 lcStock183 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq502 : lcUBinaryAt 64 8 1 lcStock183 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq503 : lcUBinaryAt 64 8 1 lcStock183 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq504 : lcUAtom 64 8 1 lcStock183 lcPin1 = false := by
  apply lcUAtomSplit lcq497
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq500 (ec lcq501 (ec lcq502 (ec lcq503 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq505 : lcUUnaryAt 64 8 1 lcStock183 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq506 : lcUBinaryAt 64 8 1 lcStock183 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq507 : lcUBinaryAt 64 8 1 lcStock183 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq508 : lcUAtom 64 8 1 lcStock183 lcPin2 = false := by
  apply lcUAtomSplit lcq505
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq506 (ec lcq507 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq509 : lcUUnaryAt 64 8 1 lcStock183 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq510 : lcUBinaryAt 64 8 1 lcStock183 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq511 : lcUBinaryAt 64 8 1 lcStock183 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq512 : lcUBinaryAt 64 8 1 lcStock183 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq513 : lcUAtom 64 8 1 lcStock183 lcPin4 = false := by
  apply lcUAtomSplit lcq509
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq510 (ec (by decide +kernel) (ec lcq511 (ec lcq512 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq514 : lcUAtom 64 8 1 lcStock183 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq515 : lcUAtom 64 8 1 lcStock183 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed183n1 : lcUFast 64 9 1 lcStock183 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq496 (ec lcq504 (ec lcq508 (ec lcq513 (ec lcq514 (ec lcq515 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq516 : lcUUnaryAt 64 8 2 lcStock183 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq517 : lcUBinaryAt 64 8 2 lcStock183 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq518 : lcUBinaryAt 64 8 2 lcStock183 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq519 : lcUBinaryAt 64 8 2 lcStock183 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq520 : lcUBinaryAt 64 8 2 lcStock183 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq521 : lcUBinaryAt 64 8 2 lcStock183 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq522 : lcUAtom 64 8 2 lcStock183 lcPin0 = false := by
  apply lcUAtomSplit lcq516
  exact (ec (by decide +kernel) (ec lcq517 (ec lcq518 (ec lcq519 (ec lcq520 (ec lcq521 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq523 : lcUUnaryAt 64 8 2 lcStock183 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq524 : lcUBinaryAt 64 8 2 lcStock183 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq525 : lcUBinaryAt 64 8 2 lcStock183 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq526 : lcUAtom 64 8 2 lcStock183 lcPin1 = false := by
  apply lcUAtomSplit lcq523
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq524 (ec lcq525 (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq527 : lcUAtom 64 8 2 lcStock183 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq528 : lcUAtom 64 8 2 lcStock183 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq529 : lcUAtom 64 8 2 lcStock183 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq530 : lcUAtom 64 8 2 lcStock183 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed183n2 : lcUFast 64 9 2 lcStock183 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq522 (ec lcq526 (ec lcq527 (ec lcq528 (ec lcq529 (ec lcq530 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed183n3 : lcUFast 64 9 3 lcStock183 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed183n4 : lcUFast 64 9 4 lcStock183 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq531 : lcUUnaryAt 64 8 1 lcStock187 lcPin0 = false := by decide +kernel

def lcq532 : List Nat := [(lcPin0 ||| lcPin1), lcPin0, lcPin3, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq533 : lcUAtom 64 7 1 lcq532 (lcPin0 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq534 : lcUAtom 64 7 1 lcq532 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq535 : lcUAtom 64 7 1 lcq532 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq536 : lcUAtom 64 7 1 lcq532 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq537 : lcUAtom 64 7 1 lcq532 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq538 : lcUAtom 64 7 1 lcq532 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq539 : lcUFast 64 8 1 ((lcPin0 ||| lcPin1) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin1)) = false := by
  change lcUFast 64 8 1 lcq532 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq533 (ec lcq534 (ec lcq535 (ec lcq536 (ec lcq537 (ec lcq538 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq540 : lcUBinaryAt 64 8 1 lcStock187 lcPin0 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq539]
  decide +kernel

def lcq541 : List Nat := [(lcPin0 ||| lcPin3), lcPin0, lcPin1, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq542 : lcUAtom 64 7 1 lcq541 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq543 : lcUAtom 64 7 1 lcq541 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq544 : lcUAtom 64 7 1 lcq541 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq545 : lcUAtom 64 7 1 lcq541 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq546 : lcUAtom 64 7 1 lcq541 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq547 : lcUAtom 64 7 1 lcq541 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq548 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq541 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq542 (ec lcq543 (ec lcq544 (ec lcq545 (ec lcq546 (ec lcq547 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq549 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock187.erase lcPin0).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq550 : lcUBinaryAt 64 8 1 lcStock187 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq548, lcq549]
  decide +kernel

def lcq551 : List Nat := [(lcPin0 ||| lcPin4), lcPin0, lcPin1, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq552 : lcUAtom 64 7 1 lcq551 (lcPin0 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq553 : lcUAtom 64 7 1 lcq551 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq554 : lcUAtom 64 7 1 lcq551 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq555 : lcUAtom 64 7 1 lcq551 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq556 : lcUAtom 64 7 1 lcq551 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq557 : lcUAtom 64 7 1 lcq551 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq558 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq551 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq552 (ec lcq553 (ec lcq554 (ec lcq555 (ec lcq556 (ec lcq557 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq559 : lcUBinaryAt 64 8 1 lcStock187 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq558]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq560 : lcUBinaryAt 64 8 1 lcStock187 lcPin0 lcPin5 = false := by decide +kernel

def lcq561 : List Nat := [(lcPin0 ||| lcPin7), lcPin0, lcPin1, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq562 : lcUAtom 64 7 1 lcq561 (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq563 : lcUAtom 64 7 1 lcq561 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq564 : lcUAtom 64 7 1 lcq561 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq565 : lcUAtom 64 7 1 lcq561 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq566 : lcUAtom 64 7 1 lcq561 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq567 : lcUAtom 64 7 1 lcq561 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq568 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq561 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq562 (ec lcq563 (ec lcq564 (ec lcq565 (ec lcq566 (ec lcq567 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq569 : lcUBinaryAt 64 8 1 lcStock187 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq568]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq570 : lcUAtom 64 8 1 lcStock187 lcPin0 = false := by
  apply lcUAtomSplit lcq531
  exact (ec (by decide +kernel) (ec lcq540 (ec lcq550 (ec lcq559 (ec lcq560 (ec lcq569 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq571 : lcUUnaryAt 64 8 1 lcStock187 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq572 : lcUBinaryAt 64 8 1 lcStock187 lcPin1 lcPin3 = false := by decide +kernel

def lcq573 : List Nat := [(lcPin1 ||| lcPin4), lcPin0, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq574 : lcUAtom 64 7 1 lcq573 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq575 : lcUUnaryAt 64 7 1 lcq573 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq576 : lcUBinaryAt 64 7 1 lcq573 lcPin0 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq577 : lcUBinaryAt 64 7 1 lcq573 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq578 : lcUBinaryAt 64 7 1 lcq573 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq579 : lcUBinaryAt 64 7 1 lcq573 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq580 : lcUAtom 64 7 1 lcq573 lcPin0 = false := by
  apply lcUAtomSplit lcq575
  exact (ec lcq576 (ec (by decide +kernel) (ec lcq577 (ec lcq578 (ec lcq579 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq581 : lcUAtom 64 7 1 lcq573 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq582 : lcUAtom 64 7 1 lcq573 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq583 : lcUAtom 64 7 1 lcq573 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq584 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: ((lcStock187.erase lcPin1).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq573 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq574 (ec lcq580 (ec lcq581 (ec lcq582 (ec lcq583 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq585 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: lcPin1 :: ((lcStock187.erase lcPin1).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq586 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: lcPin4 :: ((lcStock187.erase lcPin1).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq587 : lcUBinaryAt 64 8 1 lcStock187 lcPin1 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq584, lcq585, lcq586]
  decide +kernel

def lcq588 : List Nat := [(lcPin1 ||| lcPin5), lcPin5, lcPin0, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq589 : lcUAtom 64 7 1 lcq588 (lcPin1 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq590 : lcUAtom 64 7 1 lcq588 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq591 : lcUAtom 64 7 1 lcq588 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq592 : lcUAtom 64 7 1 lcq588 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq593 : lcUAtom 64 7 1 lcq588 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq594 : lcUAtom 64 7 1 lcq588 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq595 : lcUFast 64 8 1 ((lcPin1 ||| lcPin5) :: lcPin5 :: ((lcStock187.erase lcPin1).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq588 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq589 (ec lcq590 (ec lcq591 (ec lcq592 (ec lcq593 (ec lcq594 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq596 : lcUBinaryAt 64 8 1 lcStock187 lcPin1 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq595]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq597 : lcUBinaryAt 64 8 1 lcStock187 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq598 : lcUAtom 64 8 1 lcStock187 lcPin1 = false := by
  apply lcUAtomSplit lcq571
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq572 (ec lcq587 (ec lcq596 (ec lcq597 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq599 : lcUAtom 64 8 1 lcStock187 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq600 : lcUUnaryAt 64 8 1 lcStock187 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq601 : lcUBinaryAt 64 8 1 lcStock187 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq602 : lcUFast 64 8 1 ((lcPin4 ||| lcPin5) :: lcPin5 :: ((lcStock187.erase lcPin4).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq603 : lcUBinaryAt 64 8 1 lcStock187 lcPin4 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq602]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq604 : lcUBinaryAt 64 8 1 lcStock187 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq605 : lcUAtom 64 8 1 lcStock187 lcPin4 = false := by
  apply lcUAtomSplit lcq600
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq601 (ec (by decide +kernel) (ec lcq603 (ec lcq604 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq606 : lcUUnaryAt 64 8 1 lcStock187 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq607 : lcUBinaryAt 64 8 1 lcStock187 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq608 : lcUFast 64 8 1 ((lcPin5 ||| lcPin7) :: lcPin5 :: ((lcStock187.erase lcPin5).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq609 : lcUFast 64 8 1 ((lcPin5 ||| lcPin7) :: lcPin7 :: ((lcStock187.erase lcPin5).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq610 : lcUBinaryAt 64 8 1 lcStock187 lcPin5 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq608, lcq609]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq611 : lcUAtom 64 8 1 lcStock187 lcPin5 = false := by
  apply lcUAtomSplit lcq606
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq607 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq610 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq612 : lcUUnaryAt 64 8 1 lcStock187 lcPin7 = false := by decide +kernel

def lcq613 : List Nat := [(lcPin7 ||| lcPin3), lcPin0, lcPin1, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq614 : lcUAtom 64 7 1 lcq613 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq615 : lcUUnaryAt 64 7 1 lcq613 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq616 : lcUBinaryAt 64 7 1 lcq613 lcPin0 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq617 : lcUBinaryAt 64 7 1 lcq613 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq618 : lcUBinaryAt 64 7 1 lcq613 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq619 : lcUBinaryAt 64 7 1 lcq613 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq620 : lcUAtom 64 7 1 lcq613 lcPin0 = false := by
  apply lcUAtomSplit lcq615
  exact (ec lcq616 (ec (by decide +kernel) (ec lcq617 (ec lcq618 (ec lcq619 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq621 : lcUAtom 64 7 1 lcq613 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq622 : lcUAtom 64 7 1 lcq613 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq623 : lcUAtom 64 7 1 lcq613 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq624 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: ((lcStock187.erase lcPin7).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq613 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq614 (ec lcq620 (ec lcq621 (ec lcq622 (ec lcq623 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq625 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: lcPin7 :: ((lcStock187.erase lcPin7).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq626 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: lcPin3 :: ((lcStock187.erase lcPin7).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq627 : lcUBinaryAt 64 8 1 lcStock187 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq624, lcq625, lcq626]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq628 : lcUAtom 64 8 1 lcStock187 lcPin7 = false := by
  apply lcUAtomSplit lcq612
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq627 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed187n1 : lcUFast 64 9 1 lcStock187 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq570 (ec lcq598 (ec lcq599 (ec lcq605 (ec lcq611 (ec lcq628 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq629 : lcUUnaryAt 64 8 2 lcStock187 lcPin0 = false := by decide +kernel

def lcq630 : List Nat := [(lcPin0 ||| lcPin1), lcPin0, lcPin3, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq631 : lcUAtom 64 7 2 lcq630 (lcPin0 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq632 : lcUAtom 64 7 2 lcq630 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq633 : lcUAtom 64 7 2 lcq630 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq634 : lcUAtom 64 7 2 lcq630 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq635 : lcUAtom 64 7 2 lcq630 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq636 : lcUAtom 64 7 2 lcq630 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq637 : lcUFast 64 8 2 ((lcPin0 ||| lcPin1) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin1)) = false := by
  change lcUFast 64 8 2 lcq630 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq631 (ec lcq632 (ec lcq633 (ec lcq634 (ec lcq635 (ec lcq636 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq638 : lcUBinaryAt 64 8 2 lcStock187 lcPin0 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq637]
  decide +kernel

def lcq639 : List Nat := [(lcPin0 ||| lcPin3), lcPin0, lcPin1, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq640 : lcUAtom 64 7 2 lcq639 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq641 : lcUAtom 64 7 2 lcq639 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq642 : lcUAtom 64 7 2 lcq639 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq643 : lcUAtom 64 7 2 lcq639 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq644 : lcUAtom 64 7 2 lcq639 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq645 : lcUAtom 64 7 2 lcq639 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq646 : lcUFast 64 8 2 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq639 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq640 (ec lcq641 (ec lcq642 (ec lcq643 (ec lcq644 (ec lcq645 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq647 : lcUBinaryAt 64 8 2 lcStock187 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq646]
  decide +kernel

def lcq648 : List Nat := [(lcPin0 ||| lcPin4), lcPin0, lcPin1, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq649 : lcUAtom 64 7 2 lcq648 (lcPin0 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq650 : lcUAtom 64 7 2 lcq648 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq651 : lcUAtom 64 7 2 lcq648 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq652 : lcUAtom 64 7 2 lcq648 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq653 : lcUAtom 64 7 2 lcq648 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq654 : lcUAtom 64 7 2 lcq648 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq655 : lcUFast 64 8 2 ((lcPin0 ||| lcPin4) :: lcPin0 :: ((lcStock187.erase lcPin0).erase lcPin4)) = false := by
  change lcUFast 64 8 2 lcq648 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq649 (ec lcq650 (ec lcq651 (ec lcq652 (ec lcq653 (ec lcq654 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq656 : lcUBinaryAt 64 8 2 lcStock187 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq655]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq657 : lcUBinaryAt 64 8 2 lcStock187 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq658 : lcUAtom 64 8 2 lcStock187 lcPin0 = false := by
  apply lcUAtomSplit lcq629
  exact (ec (by decide +kernel) (ec lcq638 (ec lcq647 (ec lcq656 (ec (by decide +kernel) (ec lcq657 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq659 : lcUUnaryAt 64 8 2 lcStock187 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq660 : lcUBinaryAt 64 8 2 lcStock187 lcPin1 lcPin3 = false := by decide +kernel

def lcq661 : List Nat := [(lcPin1 ||| lcPin4), lcPin0, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq662 : lcUAtom 64 7 2 lcq661 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq663 : lcUUnaryAt 64 7 2 lcq661 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq664 : lcUBinaryAt 64 7 2 lcq661 lcPin0 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq665 : lcUBinaryAt 64 7 2 lcq661 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq666 : lcUBinaryAt 64 7 2 lcq661 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq667 : lcUAtom 64 7 2 lcq661 lcPin0 = false := by
  apply lcUAtomSplit lcq663
  exact (ec lcq664 (ec (by decide +kernel) (ec lcq665 (ec (by decide +kernel) (ec lcq666 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq668 : lcUAtom 64 7 2 lcq661 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq669 : lcUAtom 64 7 2 lcq661 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq670 : lcUAtom 64 7 2 lcq661 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq671 : lcUFast 64 8 2 ((lcPin1 ||| lcPin4) :: ((lcStock187.erase lcPin1).erase lcPin4)) = false := by
  change lcUFast 64 8 2 lcq661 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq662 (ec lcq667 (ec lcq668 (ec lcq669 (ec lcq670 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq672 : lcUBinaryAt 64 8 2 lcStock187 lcPin1 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq671]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq673 : lcUBinaryAt 64 8 2 lcStock187 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq674 : lcUAtom 64 8 2 lcStock187 lcPin1 = false := by
  apply lcUAtomSplit lcq659
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq660 (ec lcq672 (ec lcq673 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq675 : lcUAtom 64 8 2 lcStock187 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq676 : lcUAtom 64 8 2 lcStock187 lcPin4 = false := by decide +kernel

def lcq677 : List Nat := [(lcPin5 ^^^ lcMask 64), lcPin0, lcPin1, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq678 : lcUAtom 64 7 1 lcq677 (lcPin5 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq679 : lcUAtom 64 7 1 lcq677 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq680 : lcUAtom 64 7 1 lcq677 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq681 : lcUAtom 64 7 1 lcq677 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq682 : lcUAtom 64 7 1 lcq677 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq683 : lcUAtom 64 7 1 lcq677 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq684 : lcUFast 64 8 1 ((lcPin5 ^^^ lcMask 64) :: (lcStock187.erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq677 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq678 (ec lcq679 (ec lcq680 (ec lcq681 (ec lcq682 (ec lcq683 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq685 : lcUUnaryAt 64 8 2 lcStock187 lcPin5 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq684]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq686 : lcUBinaryAt 64 8 2 lcStock187 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq687 : lcUBinaryAt 64 8 2 lcStock187 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq688 : lcUAtom 64 8 2 lcStock187 lcPin5 = false := by
  apply lcUAtomSplit lcq685
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq686 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq687 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq689 : lcUUnaryAt 64 8 2 lcStock187 lcPin7 = false := by decide +kernel

def lcq690 : List Nat := [(lcPin7 ||| lcPin3), lcPin0, lcPin1, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq691 : lcUAtom 64 7 2 lcq690 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq692 : lcUAtom 64 7 2 lcq690 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq693 : lcUAtom 64 7 2 lcq690 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq694 : lcUAtom 64 7 2 lcq690 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq695 : lcUAtom 64 7 2 lcq690 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq696 : lcUFast 64 8 2 ((lcPin7 ||| lcPin3) :: ((lcStock187.erase lcPin7).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq690 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq691 (ec lcq692 (ec lcq693 (ec lcq694 (ec lcq695 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq697 : lcUBinaryAt 64 8 2 lcStock187 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq696]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq698 : lcUAtom 64 8 2 lcStock187 lcPin7 = false := by
  apply lcUAtomSplit lcq689
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq697 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed187n2 : lcUFast 64 9 2 lcStock187 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq658 (ec lcq674 (ec lcq675 (ec lcq676 (ec lcq688 (ec lcq698 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq699 : lcUAtom 64 8 3 lcStock187 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq700 : lcUAtom 64 8 3 lcStock187 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq701 : lcUAtom 64 8 3 lcStock187 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq702 : lcUAtom 64 8 3 lcStock187 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq703 : lcUAtom 64 8 3 lcStock187 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq704 : lcUAtom 64 8 3 lcStock187 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed187n3 : lcUFast 64 9 3 lcStock187 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq699 (ec lcq700 (ec lcq701 (ec lcq702 (ec lcq703 (ec lcq704 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed187n4 : lcUFast 64 9 4 lcStock187 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq705 : lcUUnaryAt 64 8 1 lcStock189 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq706 : lcUBinaryAt 64 8 1 lcStock189 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq707 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin0 :: ((lcStock189.erase lcPin0).erase lcPin3)) = false := by decide +kernel

def lcq708 : List Nat := [(lcPin0 ||| lcPin3), lcPin3, lcPin2, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq709 : lcUAtom 64 7 1 lcq708 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq710 : lcUAtom 64 7 1 lcq708 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq711 : lcUAtom 64 7 1 lcq708 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq712 : lcUAtom 64 7 1 lcq708 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq713 : lcUAtom 64 7 1 lcq708 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq714 : lcUAtom 64 7 1 lcq708 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq715 : lcUFast 64 8 1 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq708 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq709 (ec lcq710 (ec lcq711 (ec lcq712 (ec lcq713 (ec lcq714 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq716 : lcUBinaryAt 64 8 1 lcStock189 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq707, lcq715]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq717 : lcUBinaryAt 64 8 1 lcStock189 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq718 : lcUBinaryAt 64 8 1 lcStock189 lcPin0 lcPin5 = false := by decide +kernel

def lcq719 : List Nat := [(lcPin0 ||| lcPin7), lcPin2, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq720 : lcUAtom 64 7 1 lcq719 (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq721 : lcUAtom 64 7 1 lcq719 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq722 : lcUAtom 64 7 1 lcq719 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq723 : lcUAtom 64 7 1 lcq719 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq724 : lcUAtom 64 7 1 lcq719 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq725 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: ((lcStock189.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq719 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq720 (ec lcq721 (ec lcq722 (ec lcq723 (ec lcq724 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq726 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: lcPin0 :: ((lcStock189.erase lcPin0).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq727 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: lcPin7 :: ((lcStock189.erase lcPin0).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq728 : lcUBinaryAt 64 8 1 lcStock189 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq725, lcq726, lcq727]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq729 : lcUAtom 64 8 1 lcStock189 lcPin0 = false := by
  apply lcUAtomSplit lcq705
  exact (ec (by decide +kernel) (ec lcq706 (ec lcq716 (ec lcq717 (ec lcq718 (ec lcq728 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq730 : lcUUnaryAt 64 8 1 lcStock189 lcPin2 = false := by decide +kernel

def lcq731 : List Nat := [(lcPin2 ||| lcPin3), lcPin3, lcPin0, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq732 : lcUAtom 64 7 1 lcq731 (lcPin2 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq733 : lcUAtom 64 7 1 lcq731 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq734 : lcUAtom 64 7 1 lcq731 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq735 : lcUAtom 64 7 1 lcq731 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq736 : lcUAtom 64 7 1 lcq731 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq737 : lcUAtom 64 7 1 lcq731 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq738 : lcUFast 64 8 1 ((lcPin2 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin2).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq731 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq732 (ec lcq733 (ec lcq734 (ec lcq735 (ec lcq736 (ec lcq737 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq739 : lcUBinaryAt 64 8 1 lcStock189 lcPin2 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq738]
  decide +kernel

def lcq740 : List Nat := [(lcPin2 ||| lcPin5), lcPin0, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq741 : lcUAtom 64 7 1 lcq740 (lcPin2 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq742 : lcUUnaryAt 64 7 1 lcq740 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq743 : lcUBinaryAt 64 7 1 lcq740 lcPin0 (lcPin2 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq744 : lcUBinaryAt 64 7 1 lcq740 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq745 : lcUBinaryAt 64 7 1 lcq740 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq746 : lcUBinaryAt 64 7 1 lcq740 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq747 : lcUAtom 64 7 1 lcq740 lcPin0 = false := by
  apply lcUAtomSplit lcq742
  exact (ec lcq743 (ec (by decide +kernel) (ec lcq744 (ec lcq745 (ec lcq746 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq748 : lcUAtom 64 7 1 lcq740 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq749 : lcUAtom 64 7 1 lcq740 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq750 : lcUAtom 64 7 1 lcq740 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq751 : lcUFast 64 8 1 ((lcPin2 ||| lcPin5) :: ((lcStock189.erase lcPin2).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq740 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq741 (ec lcq747 (ec lcq748 (ec lcq749 (ec lcq750 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq752 : lcUFast 64 8 1 ((lcPin2 ||| lcPin5) :: lcPin2 :: ((lcStock189.erase lcPin2).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq753 : lcUFast 64 8 1 ((lcPin2 ||| lcPin5) :: lcPin5 :: ((lcStock189.erase lcPin2).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq754 : lcUBinaryAt 64 8 1 lcStock189 lcPin2 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq751, lcq752, lcq753]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq755 : lcUBinaryAt 64 8 1 lcStock189 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq756 : lcUAtom 64 8 1 lcStock189 lcPin2 = false := by
  apply lcUAtomSplit lcq730
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq739 (ec (by decide +kernel) (ec lcq754 (ec lcq755 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq757 : lcUAtom 64 8 1 lcStock189 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq758 : lcUUnaryAt 64 8 1 lcStock189 lcPin4 = false := by decide +kernel

def lcq759 : List Nat := [(lcPin4 ||| lcPin2), lcPin4, lcPin0, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq760 : lcUAtom 64 7 1 lcq759 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq761 : lcUAtom 64 7 1 lcq759 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq762 : lcUAtom 64 7 1 lcq759 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq763 : lcUAtom 64 7 1 lcq759 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq764 : lcUAtom 64 7 1 lcq759 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq765 : lcUAtom 64 7 1 lcq759 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq766 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: lcPin4 :: ((lcStock189.erase lcPin4).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq759 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq760 (ec lcq761 (ec lcq762 (ec lcq763 (ec lcq764 (ec lcq765 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq767 : lcUBinaryAt 64 8 1 lcStock189 lcPin4 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq766]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq768 : lcUBinaryAt 64 8 1 lcStock189 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq769 : lcUFast 64 8 1 ((lcPin4 ||| lcPin5) :: lcPin4 :: ((lcStock189.erase lcPin4).erase lcPin5)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq770 : lcUBinaryAt 64 8 1 lcStock189 lcPin4 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq769]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq771 : lcUFast 64 8 1 ((lcPin4 ||| lcPin7) :: lcPin4 :: ((lcStock189.erase lcPin4).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq772 : lcUFast 64 8 1 ((lcPin4 ||| lcPin7) :: lcPin7 :: ((lcStock189.erase lcPin4).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq773 : lcUBinaryAt 64 8 1 lcStock189 lcPin4 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq771, lcq772]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq774 : lcUAtom 64 8 1 lcStock189 lcPin4 = false := by
  apply lcUAtomSplit lcq758
  exact (ec (by decide +kernel) (ec lcq767 (ec lcq768 (ec (by decide +kernel) (ec lcq770 (ec lcq773 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq775 : lcUUnaryAt 64 8 1 lcStock189 lcPin5 = false := by decide +kernel

def lcq776 : List Nat := [(lcPin5 ||| lcPin3), lcPin3, lcPin0, lcPin2, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq777 : lcUAtom 64 7 1 lcq776 (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq778 : lcUAtom 64 7 1 lcq776 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq779 : lcUAtom 64 7 1 lcq776 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq780 : lcUAtom 64 7 1 lcq776 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq781 : lcUAtom 64 7 1 lcq776 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq782 : lcUAtom 64 7 1 lcq776 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq783 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq776 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq777 (ec lcq778 (ec lcq779 (ec lcq780 (ec lcq781 (ec lcq782 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq784 : lcUBinaryAt 64 8 1 lcStock189 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq783]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq785 : lcUBinaryAt 64 8 1 lcStock189 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq786 : lcUAtom 64 8 1 lcStock189 lcPin5 = false := by
  apply lcUAtomSplit lcq775
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq784 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq785 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq787 : lcUUnaryAt 64 8 1 lcStock189 lcPin7 = false := by decide +kernel

def lcq788 : List Nat := [(lcPin7 ||| lcPin3), lcPin3, lcPin0, lcPin2, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq789 : lcUAtom 64 7 1 lcq788 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq790 : lcUAtom 64 7 1 lcq788 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq791 : lcUAtom 64 7 1 lcq788 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq792 : lcUAtom 64 7 1 lcq788 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq793 : lcUAtom 64 7 1 lcq788 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq794 : lcUAtom 64 7 1 lcq788 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq795 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin7).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq788 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq789 (ec lcq790 (ec lcq791 (ec lcq792 (ec lcq793 (ec lcq794 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq796 : lcUBinaryAt 64 8 1 lcStock189 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq795]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq797 : lcUAtom 64 8 1 lcStock189 lcPin7 = false := by
  apply lcUAtomSplit lcq787
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq796 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed189n1 : lcUFast 64 9 1 lcStock189 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq729 (ec lcq756 (ec lcq757 (ec lcq774 (ec lcq786 (ec lcq797 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq798 : lcUUnaryAt 64 8 2 lcStock189 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq799 : lcUBinaryAt 64 8 2 lcStock189 lcPin0 lcPin2 = false := by decide +kernel

def lcq800 : List Nat := [(lcPin0 ||| lcPin3), lcPin3, lcPin2, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq801 : lcUAtom 64 7 2 lcq800 (lcPin0 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq802 : lcUAtom 64 7 2 lcq800 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq803 : lcUAtom 64 7 2 lcq800 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq804 : lcUAtom 64 7 2 lcq800 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq805 : lcUAtom 64 7 2 lcq800 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq806 : lcUAtom 64 7 2 lcq800 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq807 : lcUFast 64 8 2 ((lcPin0 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin0).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq800 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq801 (ec lcq802 (ec lcq803 (ec lcq804 (ec lcq805 (ec lcq806 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq808 : lcUBinaryAt 64 8 2 lcStock189 lcPin0 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq807]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq809 : lcUBinaryAt 64 8 2 lcStock189 lcPin0 lcPin4 = false := by decide +kernel

def lcq810 : List Nat := [(lcPin0 ||| lcPin7), lcPin2, lcPin3, lcPin4, lcPin5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq811 : lcUAtom 64 7 2 lcq810 (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq812 : lcUAtom 64 7 2 lcq810 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq813 : lcUAtom 64 7 2 lcq810 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq814 : lcUAtom 64 7 2 lcq810 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq815 : lcUAtom 64 7 2 lcq810 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq816 : lcUFast 64 8 2 ((lcPin0 ||| lcPin7) :: ((lcStock189.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 64 8 2 lcq810 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq811 (ec lcq812 (ec lcq813 (ec lcq814 (ec lcq815 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq817 : lcUBinaryAt 64 8 2 lcStock189 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq816]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq818 : lcUAtom 64 8 2 lcStock189 lcPin0 = false := by
  apply lcUAtomSplit lcq798
  exact (ec (by decide +kernel) (ec lcq799 (ec lcq808 (ec lcq809 (ec (by decide +kernel) (ec lcq817 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq819 : lcUUnaryAt 64 8 2 lcStock189 lcPin2 = false := by decide +kernel

def lcq820 : List Nat := [(lcPin2 ||| lcPin3), lcPin3, lcPin0, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq821 : lcUAtom 64 7 2 lcq820 (lcPin2 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq822 : lcUAtom 64 7 2 lcq820 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq823 : lcUAtom 64 7 2 lcq820 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq824 : lcUAtom 64 7 2 lcq820 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq825 : lcUAtom 64 7 2 lcq820 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq826 : lcUAtom 64 7 2 lcq820 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq827 : lcUFast 64 8 2 ((lcPin2 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin2).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq820 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq821 (ec lcq822 (ec lcq823 (ec lcq824 (ec lcq825 (ec lcq826 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq828 : lcUBinaryAt 64 8 2 lcStock189 lcPin2 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq827]
  decide +kernel

def lcq829 : List Nat := [(lcPin2 ||| lcPin5), lcPin0, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq830 : lcUAtom 64 7 2 lcq829 (lcPin2 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq831 : lcUAtom 64 7 2 lcq829 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq832 : lcUAtom 64 7 2 lcq829 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq833 : lcUAtom 64 7 2 lcq829 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq834 : lcUAtom 64 7 2 lcq829 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq835 : lcUFast 64 8 2 ((lcPin2 ||| lcPin5) :: ((lcStock189.erase lcPin2).erase lcPin5)) = false := by
  change lcUFast 64 8 2 lcq829 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq830 (ec lcq831 (ec lcq832 (ec lcq833 (ec lcq834 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq836 : lcUBinaryAt 64 8 2 lcStock189 lcPin2 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq835]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq837 : lcUAtom 64 8 2 lcStock189 lcPin2 = false := by
  apply lcUAtomSplit lcq819
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq828 (ec (by decide +kernel) (ec lcq836 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq838 : lcUAtom 64 8 2 lcStock189 lcPin3 = false := by decide +kernel

def lcq839 : List Nat := [(lcPin4 ^^^ lcMask 64), lcPin0, lcPin2, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq840 : lcUAtom 64 7 1 lcq839 (lcPin4 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq841 : lcUAtom 64 7 1 lcq839 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq842 : lcUAtom 64 7 1 lcq839 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq843 : lcUAtom 64 7 1 lcq839 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq844 : lcUAtom 64 7 1 lcq839 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq845 : lcUAtom 64 7 1 lcq839 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq846 : lcUFast 64 8 1 ((lcPin4 ^^^ lcMask 64) :: (lcStock189.erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq839 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq840 (ec lcq841 (ec lcq842 (ec lcq843 (ec lcq844 (ec lcq845 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq847 : lcUUnaryAt 64 8 2 lcStock189 lcPin4 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq846]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq848 : lcUBinaryAt 64 8 2 lcStock189 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq849 : lcUBinaryAt 64 8 2 lcStock189 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq850 : lcUBinaryAt 64 8 2 lcStock189 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq851 : lcUAtom 64 8 2 lcStock189 lcPin4 = false := by
  apply lcUAtomSplit lcq847
  exact (ec (by decide +kernel) (ec lcq848 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq849 (ec lcq850 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq852 : lcUUnaryAt 64 8 2 lcStock189 lcPin5 = false := by decide +kernel

def lcq853 : List Nat := [(lcPin5 ||| lcPin3), lcPin3, lcPin0, lcPin2, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq854 : lcUAtom 64 7 2 lcq853 (lcPin5 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq855 : lcUAtom 64 7 2 lcq853 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq856 : lcUAtom 64 7 2 lcq853 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq857 : lcUAtom 64 7 2 lcq853 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq858 : lcUAtom 64 7 2 lcq853 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq859 : lcUAtom 64 7 2 lcq853 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq860 : lcUFast 64 8 2 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock189.erase lcPin5).erase lcPin3)) = false := by
  change lcUFast 64 8 2 lcq853 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq854 (ec lcq855 (ec lcq856 (ec lcq857 (ec lcq858 (ec lcq859 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq861 : lcUBinaryAt 64 8 2 lcStock189 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq860]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq862 : lcUBinaryAt 64 8 2 lcStock189 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq863 : lcUAtom 64 8 2 lcStock189 lcPin5 = false := by
  apply lcUAtomSplit lcq852
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq861 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq862 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq864 : lcUUnaryAt 64 8 2 lcStock189 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq865 : lcUBinaryAt 64 8 2 lcStock189 lcPin7 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq866 : lcUAtom 64 8 2 lcStock189 lcPin7 = false := by
  apply lcUAtomSplit lcq864
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq865 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed189n2 : lcUFast 64 9 2 lcStock189 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq818 (ec lcq837 (ec lcq838 (ec lcq851 (ec lcq863 (ec lcq866 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq867 : lcUAtom 64 8 3 lcStock189 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq868 : lcUAtom 64 8 3 lcStock189 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq869 : lcUAtom 64 8 3 lcStock189 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq870 : lcUAtom 64 8 3 lcStock189 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq871 : lcUAtom 64 8 3 lcStock189 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq872 : lcUAtom 64 8 3 lcStock189 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed189n3 : lcUFast 64 9 3 lcStock189 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq867 (ec lcq868 (ec lcq869 (ec lcq870 (ec lcq871 (ec lcq872 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed189n4 : lcUFast 64 9 4 lcStock189 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq873 : lcUUnaryAt 64 8 1 lcStock190 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq874 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin1 :: ((lcStock190.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq875 : lcUFast 64 8 1 ((lcPin1 ||| lcPin2) :: lcPin2 :: ((lcStock190.erase lcPin1).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq876 : lcUBinaryAt 64 8 1 lcStock190 lcPin1 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq874, lcq875]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq877 : lcUBinaryAt 64 8 1 lcStock190 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq878 : lcUBinaryAt 64 8 1 lcStock190 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq879 : lcUBinaryAt 64 8 1 lcStock190 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq880 : lcUBinaryAt 64 8 1 lcStock190 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq881 : lcUAtom 64 8 1 lcStock190 lcPin1 = false := by
  apply lcUAtomSplit lcq873
  exact (ec (by decide +kernel) (ec lcq876 (ec lcq877 (ec lcq878 (ec lcq879 (ec lcq880 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq882 : lcUUnaryAt 64 8 1 lcStock190 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq883 : lcUBinaryAt 64 8 1 lcStock190 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq884 : lcUBinaryAt 64 8 1 lcStock190 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq885 : lcUBinaryAt 64 8 1 lcStock190 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq886 : lcUAtom 64 8 1 lcStock190 lcPin2 = false := by
  apply lcUAtomSplit lcq882
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq883 (ec (by decide +kernel) (ec lcq884 (ec lcq885 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq887 : lcUAtom 64 8 1 lcStock190 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq888 : lcUUnaryAt 64 8 1 lcStock190 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq889 : lcUBinaryAt 64 8 1 lcStock190 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq890 : lcUBinaryAt 64 8 1 lcStock190 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq891 : lcUBinaryAt 64 8 1 lcStock190 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq892 : lcUBinaryAt 64 8 1 lcStock190 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq893 : lcUAtom 64 8 1 lcStock190 lcPin4 = false := by
  apply lcUAtomSplit lcq888
  exact (ec (by decide +kernel) (ec lcq889 (ec lcq890 (ec (by decide +kernel) (ec lcq891 (ec lcq892 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq894 : lcUUnaryAt 64 8 1 lcStock190 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq895 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock190.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq896 : lcUBinaryAt 64 8 1 lcStock190 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq895]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq897 : lcUBinaryAt 64 8 1 lcStock190 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq898 : lcUAtom 64 8 1 lcStock190 lcPin5 = false := by
  apply lcUAtomSplit lcq894
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq896 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq897 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq899 : lcUAtom 64 8 1 lcStock190 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed190n1 : lcUFast 64 9 1 lcStock190 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq881 (ec lcq886 (ec lcq887 (ec lcq893 (ec lcq898 (ec lcq899 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq900 : lcUUnaryAt 64 8 2 lcStock190 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq901 : lcUBinaryAt 64 8 2 lcStock190 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq902 : lcUBinaryAt 64 8 2 lcStock190 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq903 : lcUBinaryAt 64 8 2 lcStock190 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq904 : lcUBinaryAt 64 8 2 lcStock190 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq905 : lcUAtom 64 8 2 lcStock190 lcPin1 = false := by
  apply lcUAtomSplit lcq900
  exact (ec (by decide +kernel) (ec lcq901 (ec lcq902 (ec lcq903 (ec (by decide +kernel) (ec lcq904 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq906 : lcUAtom 64 8 2 lcStock190 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq907 : lcUAtom 64 8 2 lcStock190 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq908 : lcUAtom 64 8 2 lcStock190 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq909 : lcUUnaryAt 64 8 2 lcStock190 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq910 : lcUBinaryAt 64 8 2 lcStock190 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq911 : lcUBinaryAt 64 8 2 lcStock190 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq912 : lcUAtom 64 8 2 lcStock190 lcPin5 = false := by
  apply lcUAtomSplit lcq909
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq910 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq911 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq913 : lcUAtom 64 8 2 lcStock190 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed190n2 : lcUFast 64 9 2 lcStock190 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq905 (ec lcq906 (ec lcq907 (ec lcq908 (ec lcq912 (ec lcq913 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed190n3 : lcUFast 64 9 3 lcStock190 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed190n4 : lcUFast 64 9 4 lcStock190 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq914 : lcUUnaryAt 64 8 1 lcStock191 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq915 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq916 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq917 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq918 : lcUFast 64 8 1 ((lcPin0 ||| lcPin4) :: ((lcStock191.erase lcPin0).erase lcPin4)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq919 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq918]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq920 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq921 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: ((lcStock191.erase lcPin0).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq922 : lcUBinaryAt 64 8 1 lcStock191 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq921]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq923 : lcUAtom 64 8 1 lcStock191 lcPin0 = false := by
  apply lcUAtomSplit lcq914
  exact (ec (by decide +kernel) (ec lcq915 (ec lcq916 (ec lcq917 (ec lcq919 (ec lcq920 (ec lcq922 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq924 : lcUUnaryAt 64 8 1 lcStock191 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq925 : lcUBinaryAt 64 8 1 lcStock191 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq926 : lcUBinaryAt 64 8 1 lcStock191 lcPin1 lcPin3 = false := by decide +kernel

def lcq927 : List Nat := [(lcPin1 ||| lcPin4), lcPin0, lcPin2, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq928 : lcUAtom 64 7 1 lcq927 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq929 : lcUAtom 64 7 1 lcq927 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq930 : lcUAtom 64 7 1 lcq927 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq931 : lcUAtom 64 7 1 lcq927 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq932 : lcUAtom 64 7 1 lcq927 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq933 : lcUAtom 64 7 1 lcq927 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq934 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: ((lcStock191.erase lcPin1).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq927 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq928 (ec lcq929 (ec lcq930 (ec lcq931 (ec lcq932 (ec lcq933 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq935 : lcUBinaryAt 64 8 1 lcStock191 lcPin1 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq934]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq936 : lcUBinaryAt 64 8 1 lcStock191 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq937 : lcUBinaryAt 64 8 1 lcStock191 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq938 : lcUAtom 64 8 1 lcStock191 lcPin1 = false := by
  apply lcUAtomSplit lcq924
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq925 (ec lcq926 (ec lcq935 (ec lcq936 (ec lcq937 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq939 : lcUUnaryAt 64 8 1 lcStock191 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq940 : lcUBinaryAt 64 8 1 lcStock191 lcPin2 lcPin3 = false := by decide +kernel

def lcq941 : List Nat := [(lcPin2 ||| lcPin5), lcPin0, lcPin1, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq942 : lcUAtom 64 7 1 lcq941 (lcPin2 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq943 : lcUAtom 64 7 1 lcq941 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq944 : lcUAtom 64 7 1 lcq941 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq945 : lcUAtom 64 7 1 lcq941 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq946 : lcUAtom 64 7 1 lcq941 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq947 : lcUAtom 64 7 1 lcq941 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq948 : lcUFast 64 8 1 ((lcPin2 ||| lcPin5) :: ((lcStock191.erase lcPin2).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq941 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq942 (ec lcq943 (ec lcq944 (ec lcq945 (ec lcq946 (ec lcq947 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq949 : lcUBinaryAt 64 8 1 lcStock191 lcPin2 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq948]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq950 : lcUBinaryAt 64 8 1 lcStock191 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq951 : lcUAtom 64 8 1 lcStock191 lcPin2 = false := by
  apply lcUAtomSplit lcq939
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq940 (ec (by decide +kernel) (ec lcq949 (ec lcq950 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq952 : lcUAtom 64 8 1 lcStock191 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq953 : lcUAtom 64 8 1 lcStock191 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq954 : lcUUnaryAt 64 8 1 lcStock191 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq955 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock191.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq956 : lcUBinaryAt 64 8 1 lcStock191 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq955]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq957 : lcUBinaryAt 64 8 1 lcStock191 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq958 : lcUAtom 64 8 1 lcStock191 lcPin5 = false := by
  apply lcUAtomSplit lcq954
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq956 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq957 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq959 : lcUUnaryAt 64 8 1 lcStock191 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq960 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: ((lcStock191.erase lcPin7).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq961 : lcUBinaryAt 64 8 1 lcStock191 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq960]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq962 : lcUAtom 64 8 1 lcStock191 lcPin7 = false := by
  apply lcUAtomSplit lcq959
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq961 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed191n1 : lcUFast 64 9 1 lcStock191 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq923 (ec lcq938 (ec lcq951 (ec lcq952 (ec lcq953 (ec lcq958 (ec lcq962 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq963 : lcUAtom 64 8 2 lcStock191 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq964 : lcUAtom 64 8 2 lcStock191 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq965 : lcUAtom 64 8 2 lcStock191 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq966 : lcUAtom 64 8 2 lcStock191 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq967 : lcUAtom 64 8 2 lcStock191 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq968 : lcUAtom 64 8 2 lcStock191 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq969 : lcUAtom 64 8 2 lcStock191 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed191n2 : lcUFast 64 9 2 lcStock191 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq963 (ec lcq964 (ec lcq965 (ec lcq966 (ec lcq967 (ec lcq968 (ec lcq969 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed191n3 : lcUFast 64 9 3 lcStock191 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq970 : lcUUnaryAt 64 8 1 lcStock215 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq971 : lcUBinaryAt 64 8 1 lcStock215 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq972 : lcUBinaryAt 64 8 1 lcStock215 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq973 : lcUBinaryAt 64 8 1 lcStock215 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq974 : lcUBinaryAt 64 8 1 lcStock215 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq975 : lcUBinaryAt 64 8 1 lcStock215 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq976 : lcUAtom 64 8 1 lcStock215 lcPin0 = false := by
  apply lcUAtomSplit lcq970
  exact (ec (by decide +kernel) (ec lcq971 (ec lcq972 (ec lcq973 (ec lcq974 (ec lcq975 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq977 : lcUUnaryAt 64 8 1 lcStock215 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq978 : lcUBinaryAt 64 8 1 lcStock215 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq979 : lcUBinaryAt 64 8 1 lcStock215 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq980 : lcUBinaryAt 64 8 1 lcStock215 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq981 : lcUBinaryAt 64 8 1 lcStock215 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq982 : lcUAtom 64 8 1 lcStock215 lcPin1 = false := by
  apply lcUAtomSplit lcq977
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq978 (ec lcq979 (ec lcq980 (ec lcq981 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq983 : lcUAtom 64 8 1 lcStock215 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq984 : lcUUnaryAt 64 8 1 lcStock215 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq985 : lcUBinaryAt 64 8 1 lcStock215 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq986 : lcUBinaryAt 64 8 1 lcStock215 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq987 : lcUBinaryAt 64 8 1 lcStock215 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq988 : lcUAtom 64 8 1 lcStock215 lcPin4 = false := by
  apply lcUAtomSplit lcq984
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq985 (ec (by decide +kernel) (ec lcq986 (ec lcq987 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq989 : lcUAtom 64 8 1 lcStock215 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq990 : lcUAtom 64 8 1 lcStock215 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed215n1 : lcUFast 64 9 1 lcStock215 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq976 (ec lcq982 (ec lcq983 (ec lcq988 (ec lcq989 (ec lcq990 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq991 : lcUAtom 64 8 2 lcStock215 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq992 : lcUAtom 64 8 2 lcStock215 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq993 : lcUAtom 64 8 2 lcStock215 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq994 : lcUAtom 64 8 2 lcStock215 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq995 : lcUAtom 64 8 2 lcStock215 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq996 : lcUAtom 64 8 2 lcStock215 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed215n2 : lcUFast 64 9 2 lcStock215 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq991 (ec lcq992 (ec lcq993 (ec lcq994 (ec lcq995 (ec lcq996 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed215n3 : lcUFast 64 9 3 lcStock215 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed215n4 : lcUFast 64 9 4 lcStock215 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq997 : lcUUnaryAt 64 8 1 lcStock219 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq998 : lcUFast 64 8 1 ((lcPin0 ||| lcPin1) :: lcPin0 :: ((lcStock219.erase lcPin0).erase lcPin1)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq999 : lcUFast 64 8 1 ((lcPin0 ||| lcPin1) :: lcPin1 :: ((lcStock219.erase lcPin0).erase lcPin1)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1000 : lcUBinaryAt 64 8 1 lcStock219 lcPin0 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq998, lcq999]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1001 : lcUBinaryAt 64 8 1 lcStock219 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1002 : lcUBinaryAt 64 8 1 lcStock219 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1003 : lcUBinaryAt 64 8 1 lcStock219 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1004 : lcUBinaryAt 64 8 1 lcStock219 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1005 : lcUAtom 64 8 1 lcStock219 lcPin0 = false := by
  apply lcUAtomSplit lcq997
  exact (ec (by decide +kernel) (ec lcq1000 (ec lcq1001 (ec lcq1002 (ec lcq1003 (ec lcq1004 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1006 : lcUUnaryAt 64 8 1 lcStock219 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1007 : lcUBinaryAt 64 8 1 lcStock219 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1008 : lcUBinaryAt 64 8 1 lcStock219 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1009 : lcUBinaryAt 64 8 1 lcStock219 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1010 : lcUBinaryAt 64 8 1 lcStock219 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1011 : lcUAtom 64 8 1 lcStock219 lcPin1 = false := by
  apply lcUAtomSplit lcq1006
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1007 (ec lcq1008 (ec lcq1009 (ec lcq1010 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1012 : lcUAtom 64 8 1 lcStock219 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1013 : lcUUnaryAt 64 8 1 lcStock219 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1014 : lcUBinaryAt 64 8 1 lcStock219 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1015 : lcUFast 64 8 1 ((lcPin4 ||| lcPin6) :: lcPin4 :: ((lcStock219.erase lcPin4).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1016 : lcUFast 64 8 1 ((lcPin4 ||| lcPin6) :: lcPin6 :: ((lcStock219.erase lcPin4).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1017 : lcUBinaryAt 64 8 1 lcStock219 lcPin4 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1015, lcq1016]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1018 : lcUBinaryAt 64 8 1 lcStock219 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1019 : lcUAtom 64 8 1 lcStock219 lcPin4 = false := by
  apply lcUAtomSplit lcq1013
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1014 (ec (by decide +kernel) (ec lcq1017 (ec lcq1018 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1020 : lcUUnaryAt 64 8 1 lcStock219 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1021 : lcUBinaryAt 64 8 1 lcStock219 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1022 : lcUBinaryAt 64 8 1 lcStock219 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1023 : lcUAtom 64 8 1 lcStock219 lcPin6 = false := by
  apply lcUAtomSplit lcq1020
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1021 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1022 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1024 : lcUUnaryAt 64 8 1 lcStock219 lcPin7 = false := by decide +kernel

def lcq1025 : List Nat := [(lcPin7 ||| lcPin3), lcPin0, lcPin1, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1026 : lcUAtom 64 7 1 lcq1025 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1027 : lcUAtom 64 7 1 lcq1025 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1028 : lcUAtom 64 7 1 lcq1025 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1029 : lcUAtom 64 7 1 lcq1025 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1030 : lcUAtom 64 7 1 lcq1025 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1031 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: ((lcStock219.erase lcPin7).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1025 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1026 (ec lcq1027 (ec lcq1028 (ec lcq1029 (ec lcq1030 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1032 : lcUBinaryAt 64 8 1 lcStock219 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1031]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1033 : lcUAtom 64 8 1 lcStock219 lcPin7 = false := by
  apply lcUAtomSplit lcq1024
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1032 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed219n1 : lcUFast 64 9 1 lcStock219 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1005 (ec lcq1011 (ec lcq1012 (ec lcq1019 (ec lcq1023 (ec lcq1033 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1034 : lcUUnaryAt 64 8 2 lcStock219 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1035 : lcUBinaryAt 64 8 2 lcStock219 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1036 : lcUBinaryAt 64 8 2 lcStock219 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1037 : lcUBinaryAt 64 8 2 lcStock219 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1038 : lcUAtom 64 8 2 lcStock219 lcPin0 = false := by
  apply lcUAtomSplit lcq1034
  exact (ec (by decide +kernel) (ec lcq1035 (ec lcq1036 (ec (by decide +kernel) (ec lcq1037 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1039 : lcUUnaryAt 64 8 2 lcStock219 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1040 : lcUBinaryAt 64 8 2 lcStock219 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1041 : lcUBinaryAt 64 8 2 lcStock219 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1042 : lcUBinaryAt 64 8 2 lcStock219 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1043 : lcUAtom 64 8 2 lcStock219 lcPin1 = false := by
  apply lcUAtomSplit lcq1039
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1040 (ec lcq1041 (ec (by decide +kernel) (ec lcq1042 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1044 : lcUAtom 64 8 2 lcStock219 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1045 : lcUAtom 64 8 2 lcStock219 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1046 : lcUAtom 64 8 2 lcStock219 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1047 : lcUAtom 64 8 2 lcStock219 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed219n2 : lcUFast 64 9 2 lcStock219 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1038 (ec lcq1043 (ec lcq1044 (ec lcq1045 (ec lcq1046 (ec lcq1047 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed219n3 : lcUFast 64 9 3 lcStock219 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed219n4 : lcUFast 64 9 4 lcStock219 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1048 : lcUUnaryAt 64 8 1 lcStock221 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1049 : lcUFast 64 8 1 ((lcPin0 ||| lcPin2) :: lcPin0 :: ((lcStock221.erase lcPin0).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1050 : lcUFast 64 8 1 ((lcPin0 ||| lcPin2) :: lcPin2 :: ((lcStock221.erase lcPin0).erase lcPin2)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1051 : lcUBinaryAt 64 8 1 lcStock221 lcPin0 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1049, lcq1050]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1052 : lcUBinaryAt 64 8 1 lcStock221 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1053 : lcUBinaryAt 64 8 1 lcStock221 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1054 : lcUBinaryAt 64 8 1 lcStock221 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1055 : lcUBinaryAt 64 8 1 lcStock221 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1056 : lcUAtom 64 8 1 lcStock221 lcPin0 = false := by
  apply lcUAtomSplit lcq1048
  exact (ec (by decide +kernel) (ec lcq1051 (ec lcq1052 (ec lcq1053 (ec lcq1054 (ec lcq1055 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1057 : lcUUnaryAt 64 8 1 lcStock221 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1058 : lcUBinaryAt 64 8 1 lcStock221 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1059 : lcUBinaryAt 64 8 1 lcStock221 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1060 : lcUBinaryAt 64 8 1 lcStock221 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1061 : lcUAtom 64 8 1 lcStock221 lcPin2 = false := by
  apply lcUAtomSplit lcq1057
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1058 (ec (by decide +kernel) (ec lcq1059 (ec lcq1060 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1062 : lcUAtom 64 8 1 lcStock221 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1063 : lcUUnaryAt 64 8 1 lcStock221 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1064 : lcUBinaryAt 64 8 1 lcStock221 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1065 : lcUBinaryAt 64 8 1 lcStock221 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1066 : lcUBinaryAt 64 8 1 lcStock221 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1067 : lcUFast 64 8 1 ((lcPin4 ||| lcPin7) :: lcPin4 :: ((lcStock221.erase lcPin4).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1068 : lcUFast 64 8 1 ((lcPin4 ||| lcPin7) :: lcPin7 :: ((lcStock221.erase lcPin4).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1069 : lcUBinaryAt 64 8 1 lcStock221 lcPin4 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1067, lcq1068]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1070 : lcUAtom 64 8 1 lcStock221 lcPin4 = false := by
  apply lcUAtomSplit lcq1063
  exact (ec (by decide +kernel) (ec lcq1064 (ec lcq1065 (ec (by decide +kernel) (ec lcq1066 (ec lcq1069 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1071 : lcUUnaryAt 64 8 1 lcStock221 lcPin6 = false := by decide +kernel

def lcq1072 : List Nat := [(lcPin6 ||| lcPin3), lcPin0, lcPin2, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1073 : lcUAtom 64 7 1 lcq1072 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1074 : lcUAtom 64 7 1 lcq1072 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1075 : lcUAtom 64 7 1 lcq1072 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1076 : lcUAtom 64 7 1 lcq1072 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1077 : lcUAtom 64 7 1 lcq1072 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1078 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: ((lcStock221.erase lcPin6).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1072 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1073 (ec lcq1074 (ec lcq1075 (ec lcq1076 (ec lcq1077 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1079 : lcUBinaryAt 64 8 1 lcStock221 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1078]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1080 : lcUBinaryAt 64 8 1 lcStock221 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1081 : lcUAtom 64 8 1 lcStock221 lcPin6 = false := by
  apply lcUAtomSplit lcq1071
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1079 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1080 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1082 : lcUAtom 64 8 1 lcStock221 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed221n1 : lcUFast 64 9 1 lcStock221 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1056 (ec lcq1061 (ec lcq1062 (ec lcq1070 (ec lcq1081 (ec lcq1082 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1083 : lcUUnaryAt 64 8 2 lcStock221 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1084 : lcUBinaryAt 64 8 2 lcStock221 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1085 : lcUBinaryAt 64 8 2 lcStock221 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1086 : lcUBinaryAt 64 8 2 lcStock221 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1087 : lcUAtom 64 8 2 lcStock221 lcPin0 = false := by
  apply lcUAtomSplit lcq1083
  exact (ec (by decide +kernel) (ec lcq1084 (ec lcq1085 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1086 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1088 : lcUAtom 64 8 2 lcStock221 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1089 : lcUAtom 64 8 2 lcStock221 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1090 : lcUUnaryAt 64 8 2 lcStock221 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1091 : lcUBinaryAt 64 8 2 lcStock221 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1092 : lcUBinaryAt 64 8 2 lcStock221 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1093 : lcUBinaryAt 64 8 2 lcStock221 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1094 : lcUAtom 64 8 2 lcStock221 lcPin4 = false := by
  apply lcUAtomSplit lcq1090
  exact (ec (by decide +kernel) (ec lcq1091 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1092 (ec lcq1093 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1095 : lcUUnaryAt 64 8 2 lcStock221 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1096 : lcUBinaryAt 64 8 2 lcStock221 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1097 : lcUBinaryAt 64 8 2 lcStock221 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1098 : lcUAtom 64 8 2 lcStock221 lcPin6 = false := by
  apply lcUAtomSplit lcq1095
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1096 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1097 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1099 : lcUAtom 64 8 2 lcStock221 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed221n2 : lcUFast 64 9 2 lcStock221 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1087 (ec lcq1088 (ec lcq1089 (ec lcq1094 (ec lcq1098 (ec lcq1099 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed221n3 : lcUFast 64 9 3 lcStock221 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed221n4 : lcUFast 64 9 4 lcStock221 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1100 : lcUUnaryAt 64 8 1 lcStock222 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1101 : lcUBinaryAt 64 8 1 lcStock222 lcPin1 lcPin2 = false := by decide +kernel

def lcq1102 : List Nat := [(lcPin1 ||| lcPin3), lcPin3, lcPin2, lcPin4, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1103 : lcUAtom 64 7 1 lcq1102 (lcPin1 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1104 : lcUAtom 64 7 1 lcq1102 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1105 : lcUAtom 64 7 1 lcq1102 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1106 : lcUAtom 64 7 1 lcq1102 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1107 : lcUAtom 64 7 1 lcq1102 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1108 : lcUAtom 64 7 1 lcq1102 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1109 : lcUFast 64 8 1 ((lcPin1 ||| lcPin3) :: lcPin3 :: ((lcStock222.erase lcPin1).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1102 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1103 (ec lcq1104 (ec lcq1105 (ec lcq1106 (ec lcq1107 (ec lcq1108 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1110 : lcUBinaryAt 64 8 1 lcStock222 lcPin1 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1109]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1111 : lcUBinaryAt 64 8 1 lcStock222 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1112 : lcUBinaryAt 64 8 1 lcStock222 lcPin1 lcPin6 = false := by decide +kernel

def lcq1113 : List Nat := [(lcPin1 ||| lcPin7), lcPin2, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1114 : lcUAtom 64 7 1 lcq1113 (lcPin1 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1115 : lcUAtom 64 7 1 lcq1113 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1116 : lcUAtom 64 7 1 lcq1113 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1117 : lcUAtom 64 7 1 lcq1113 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1118 : lcUAtom 64 7 1 lcq1113 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1119 : lcUFast 64 8 1 ((lcPin1 ||| lcPin7) :: ((lcStock222.erase lcPin1).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1113 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1114 (ec lcq1115 (ec lcq1116 (ec lcq1117 (ec lcq1118 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1120 : lcUFast 64 8 1 ((lcPin1 ||| lcPin7) :: lcPin1 :: ((lcStock222.erase lcPin1).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1121 : lcUFast 64 8 1 ((lcPin1 ||| lcPin7) :: lcPin7 :: ((lcStock222.erase lcPin1).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1122 : lcUBinaryAt 64 8 1 lcStock222 lcPin1 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1119, lcq1120, lcq1121]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1123 : lcUAtom 64 8 1 lcStock222 lcPin1 = false := by
  apply lcUAtomSplit lcq1100
  exact (ec (by decide +kernel) (ec lcq1101 (ec lcq1110 (ec lcq1111 (ec lcq1112 (ec lcq1122 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1124 : lcUUnaryAt 64 8 1 lcStock222 lcPin2 = false := by decide +kernel

def lcq1125 : List Nat := [(lcPin2 ||| lcPin3), lcPin3, lcPin1, lcPin4, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1126 : lcUAtom 64 7 1 lcq1125 (lcPin2 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1127 : lcUAtom 64 7 1 lcq1125 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1128 : lcUAtom 64 7 1 lcq1125 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1129 : lcUAtom 64 7 1 lcq1125 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1130 : lcUAtom 64 7 1 lcq1125 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1131 : lcUAtom 64 7 1 lcq1125 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1132 : lcUFast 64 8 1 ((lcPin2 ||| lcPin3) :: lcPin3 :: ((lcStock222.erase lcPin2).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1125 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1126 (ec lcq1127 (ec lcq1128 (ec lcq1129 (ec lcq1130 (ec lcq1131 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1133 : lcUBinaryAt 64 8 1 lcStock222 lcPin2 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1132]
  decide +kernel

def lcq1134 : List Nat := [(lcPin2 ||| lcPin6), lcPin1, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1135 : lcUAtom 64 7 1 lcq1134 (lcPin2 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1136 : lcUAtom 64 7 1 lcq1134 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1137 : lcUAtom 64 7 1 lcq1134 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1138 : lcUAtom 64 7 1 lcq1134 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1139 : lcUAtom 64 7 1 lcq1134 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1140 : lcUFast 64 8 1 ((lcPin2 ||| lcPin6) :: ((lcStock222.erase lcPin2).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1134 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1135 (ec lcq1136 (ec lcq1137 (ec lcq1138 (ec lcq1139 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1141 : lcUFast 64 8 1 ((lcPin2 ||| lcPin6) :: lcPin2 :: ((lcStock222.erase lcPin2).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1142 : lcUFast 64 8 1 ((lcPin2 ||| lcPin6) :: lcPin6 :: ((lcStock222.erase lcPin2).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1143 : lcUBinaryAt 64 8 1 lcStock222 lcPin2 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1140, lcq1141, lcq1142]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1144 : lcUBinaryAt 64 8 1 lcStock222 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1145 : lcUAtom 64 8 1 lcStock222 lcPin2 = false := by
  apply lcUAtomSplit lcq1124
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1133 (ec (by decide +kernel) (ec lcq1143 (ec lcq1144 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1146 : lcUAtom 64 8 1 lcStock222 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1147 : lcUUnaryAt 64 8 1 lcStock222 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1148 : lcUBinaryAt 64 8 1 lcStock222 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1149 : lcUBinaryAt 64 8 1 lcStock222 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1150 : lcUBinaryAt 64 8 1 lcStock222 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1151 : lcUBinaryAt 64 8 1 lcStock222 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1152 : lcUAtom 64 8 1 lcStock222 lcPin4 = false := by
  apply lcUAtomSplit lcq1147
  exact (ec (by decide +kernel) (ec lcq1148 (ec lcq1149 (ec (by decide +kernel) (ec lcq1150 (ec lcq1151 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1153 : lcUUnaryAt 64 8 1 lcStock222 lcPin6 = false := by decide +kernel

def lcq1154 : List Nat := [(lcPin6 ||| lcPin3), lcPin3, lcPin1, lcPin2, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1155 : lcUAtom 64 7 1 lcq1154 (lcPin6 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1156 : lcUAtom 64 7 1 lcq1154 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1157 : lcUAtom 64 7 1 lcq1154 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1158 : lcUAtom 64 7 1 lcq1154 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1159 : lcUAtom 64 7 1 lcq1154 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1160 : lcUAtom 64 7 1 lcq1154 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1161 : lcUFast 64 8 1 ((lcPin6 ||| lcPin3) :: lcPin3 :: ((lcStock222.erase lcPin6).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1154 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1155 (ec lcq1156 (ec lcq1157 (ec lcq1158 (ec lcq1159 (ec lcq1160 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1162 : lcUBinaryAt 64 8 1 lcStock222 lcPin6 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1161]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1163 : lcUBinaryAt 64 8 1 lcStock222 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1164 : lcUAtom 64 8 1 lcStock222 lcPin6 = false := by
  apply lcUAtomSplit lcq1153
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1162 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1163 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1165 : lcUUnaryAt 64 8 1 lcStock222 lcPin7 = false := by decide +kernel

def lcq1166 : List Nat := [(lcPin7 ||| lcPin3), lcPin3, lcPin1, lcPin2, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1167 : lcUAtom 64 7 1 lcq1166 (lcPin7 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1168 : lcUAtom 64 7 1 lcq1166 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1169 : lcUAtom 64 7 1 lcq1166 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1170 : lcUAtom 64 7 1 lcq1166 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1171 : lcUAtom 64 7 1 lcq1166 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1172 : lcUAtom 64 7 1 lcq1166 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1173 : lcUFast 64 8 1 ((lcPin7 ||| lcPin3) :: lcPin3 :: ((lcStock222.erase lcPin7).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1166 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1167 (ec lcq1168 (ec lcq1169 (ec lcq1170 (ec lcq1171 (ec lcq1172 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1174 : lcUBinaryAt 64 8 1 lcStock222 lcPin7 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1173]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1175 : lcUAtom 64 8 1 lcStock222 lcPin7 = false := by
  apply lcUAtomSplit lcq1165
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1174 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed222n1 : lcUFast 64 9 1 lcStock222 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1123 (ec lcq1145 (ec lcq1146 (ec lcq1152 (ec lcq1164 (ec lcq1175 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1176 : lcUUnaryAt 64 8 2 lcStock222 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1177 : lcUBinaryAt 64 8 2 lcStock222 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1178 : lcUBinaryAt 64 8 2 lcStock222 lcPin1 lcPin3 = false := by decide +kernel

def lcq1179 : List Nat := [(lcPin1 ||| lcPin7), lcPin2, lcPin3, lcPin4, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1180 : lcUAtom 64 7 2 lcq1179 (lcPin1 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1181 : lcUAtom 64 7 2 lcq1179 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1182 : lcUAtom 64 7 2 lcq1179 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1183 : lcUAtom 64 7 2 lcq1179 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1184 : lcUAtom 64 7 2 lcq1179 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1185 : lcUFast 64 8 2 ((lcPin1 ||| lcPin7) :: ((lcStock222.erase lcPin1).erase lcPin7)) = false := by
  change lcUFast 64 8 2 lcq1179 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1180 (ec lcq1181 (ec lcq1182 (ec lcq1183 (ec lcq1184 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1186 : lcUBinaryAt 64 8 2 lcStock222 lcPin1 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1185]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1187 : lcUAtom 64 8 2 lcStock222 lcPin1 = false := by
  apply lcUAtomSplit lcq1176
  exact (ec (by decide +kernel) (ec lcq1177 (ec lcq1178 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1186 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1188 : lcUUnaryAt 64 8 2 lcStock222 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1189 : lcUBinaryAt 64 8 2 lcStock222 lcPin2 lcPin3 = false := by decide +kernel

def lcq1190 : List Nat := [(lcPin2 ||| lcPin6), lcPin1, lcPin3, lcPin4, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1191 : lcUAtom 64 7 2 lcq1190 (lcPin2 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1192 : lcUAtom 64 7 2 lcq1190 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1193 : lcUAtom 64 7 2 lcq1190 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1194 : lcUAtom 64 7 2 lcq1190 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1195 : lcUAtom 64 7 2 lcq1190 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1196 : lcUFast 64 8 2 ((lcPin2 ||| lcPin6) :: ((lcStock222.erase lcPin2).erase lcPin6)) = false := by
  change lcUFast 64 8 2 lcq1190 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1191 (ec lcq1192 (ec lcq1193 (ec lcq1194 (ec lcq1195 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1197 : lcUBinaryAt 64 8 2 lcStock222 lcPin2 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1196]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1198 : lcUAtom 64 8 2 lcStock222 lcPin2 = false := by
  apply lcUAtomSplit lcq1188
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1189 (ec (by decide +kernel) (ec lcq1197 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1199 : lcUAtom 64 8 2 lcStock222 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1200 : lcUUnaryAt 64 8 2 lcStock222 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1201 : lcUBinaryAt 64 8 2 lcStock222 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1202 : lcUBinaryAt 64 8 2 lcStock222 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1203 : lcUBinaryAt 64 8 2 lcStock222 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1204 : lcUAtom 64 8 2 lcStock222 lcPin4 = false := by
  apply lcUAtomSplit lcq1200
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1201 (ec (by decide +kernel) (ec lcq1202 (ec lcq1203 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1205 : lcUUnaryAt 64 8 2 lcStock222 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1206 : lcUBinaryAt 64 8 2 lcStock222 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1207 : lcUBinaryAt 64 8 2 lcStock222 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1208 : lcUAtom 64 8 2 lcStock222 lcPin6 = false := by
  apply lcUAtomSplit lcq1205
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1206 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1207 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1209 : lcUUnaryAt 64 8 2 lcStock222 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1210 : lcUBinaryAt 64 8 2 lcStock222 lcPin7 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1211 : lcUAtom 64 8 2 lcStock222 lcPin7 = false := by
  apply lcUAtomSplit lcq1209
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1210 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed222n2 : lcUFast 64 9 2 lcStock222 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1187 (ec lcq1198 (ec lcq1199 (ec lcq1204 (ec lcq1208 (ec lcq1211 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1212 : lcUAtom 64 8 3 lcStock222 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1213 : lcUAtom 64 8 3 lcStock222 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1214 : lcUAtom 64 8 3 lcStock222 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1215 : lcUAtom 64 8 3 lcStock222 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1216 : lcUAtom 64 8 3 lcStock222 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1217 : lcUAtom 64 8 3 lcStock222 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed222n3 : lcUFast 64 9 3 lcStock222 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1212 (ec lcq1213 (ec lcq1214 (ec lcq1215 (ec lcq1216 (ec lcq1217 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed222n4 : lcUFast 64 9 4 lcStock222 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1218 : lcUUnaryAt 64 8 1 lcStock223 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1219 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1220 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1221 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1222 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1223 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1224 : lcUBinaryAt 64 8 1 lcStock223 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1225 : lcUAtom 64 8 1 lcStock223 lcPin0 = false := by
  apply lcUAtomSplit lcq1218
  exact (ec (by decide +kernel) (ec lcq1219 (ec lcq1220 (ec lcq1221 (ec lcq1222 (ec lcq1223 (ec lcq1224 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1226 : lcUUnaryAt 64 8 1 lcStock223 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1227 : lcUBinaryAt 64 8 1 lcStock223 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1228 : lcUBinaryAt 64 8 1 lcStock223 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1229 : lcUBinaryAt 64 8 1 lcStock223 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1230 : lcUBinaryAt 64 8 1 lcStock223 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1231 : lcUBinaryAt 64 8 1 lcStock223 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1232 : lcUAtom 64 8 1 lcStock223 lcPin1 = false := by
  apply lcUAtomSplit lcq1226
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1227 (ec lcq1228 (ec lcq1229 (ec lcq1230 (ec lcq1231 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1233 : lcUUnaryAt 64 8 1 lcStock223 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1234 : lcUBinaryAt 64 8 1 lcStock223 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1235 : lcUBinaryAt 64 8 1 lcStock223 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1236 : lcUBinaryAt 64 8 1 lcStock223 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1237 : lcUAtom 64 8 1 lcStock223 lcPin2 = false := by
  apply lcUAtomSplit lcq1233
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1234 (ec (by decide +kernel) (ec lcq1235 (ec lcq1236 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1238 : lcUAtom 64 8 1 lcStock223 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1239 : lcUAtom 64 8 1 lcStock223 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1240 : lcUAtom 64 8 1 lcStock223 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1241 : lcUAtom 64 8 1 lcStock223 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed223n1 : lcUFast 64 9 1 lcStock223 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1225 (ec lcq1232 (ec lcq1237 (ec lcq1238 (ec lcq1239 (ec lcq1240 (ec lcq1241 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed223n2 : lcUFast 64 9 2 lcStock223 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed223n3 : lcUFast 64 9 3 lcStock223 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1242 : lcUUnaryAt 64 8 1 lcStock231 lcPin0 = false := by decide +kernel

def lcq1243 : List Nat := [(lcPin0 ||| lcPin1), lcPin0, lcPin2, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1244 : lcUAtom 64 7 1 lcq1243 (lcPin0 ||| lcPin1) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1245 : lcUAtom 64 7 1 lcq1243 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1246 : lcUAtom 64 7 1 lcq1243 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1247 : lcUAtom 64 7 1 lcq1243 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1248 : lcUAtom 64 7 1 lcq1243 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1249 : lcUAtom 64 7 1 lcq1243 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1250 : lcUFast 64 8 1 ((lcPin0 ||| lcPin1) :: lcPin0 :: ((lcStock231.erase lcPin0).erase lcPin1)) = false := by
  change lcUFast 64 8 1 lcq1243 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1244 (ec lcq1245 (ec lcq1246 (ec lcq1247 (ec lcq1248 (ec lcq1249 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1251 : lcUBinaryAt 64 8 1 lcStock231 lcPin0 lcPin1 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1250]
  decide +kernel

def lcq1252 : List Nat := [(lcPin0 ||| lcPin2), lcPin0, lcPin1, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1253 : lcUAtom 64 7 1 lcq1252 (lcPin0 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1254 : lcUAtom 64 7 1 lcq1252 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1255 : lcUAtom 64 7 1 lcq1252 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1256 : lcUAtom 64 7 1 lcq1252 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1257 : lcUAtom 64 7 1 lcq1252 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1258 : lcUAtom 64 7 1 lcq1252 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1259 : lcUFast 64 8 1 ((lcPin0 ||| lcPin2) :: lcPin0 :: ((lcStock231.erase lcPin0).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq1252 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1253 (ec lcq1254 (ec lcq1255 (ec lcq1256 (ec lcq1257 (ec lcq1258 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1260 : lcUBinaryAt 64 8 1 lcStock231 lcPin0 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1259]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1261 : lcUBinaryAt 64 8 1 lcStock231 lcPin0 lcPin5 = false := by decide +kernel

def lcq1262 : List Nat := [(lcPin0 ||| lcPin6), lcPin0, lcPin1, lcPin2, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1263 : lcUAtom 64 7 1 lcq1262 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1264 : lcUAtom 64 7 1 lcq1262 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1265 : lcUAtom 64 7 1 lcq1262 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1266 : lcUAtom 64 7 1 lcq1262 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1267 : lcUAtom 64 7 1 lcq1262 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1268 : lcUAtom 64 7 1 lcq1262 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1269 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: lcPin0 :: ((lcStock231.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1262 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1263 (ec lcq1264 (ec lcq1265 (ec lcq1266 (ec lcq1267 (ec lcq1268 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1270 : lcUBinaryAt 64 8 1 lcStock231 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1269]
  decide +kernel

def lcq1271 : List Nat := [(lcPin0 ||| lcPin7), lcPin0, lcPin1, lcPin2, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1272 : lcUAtom 64 7 1 lcq1271 (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1273 : lcUAtom 64 7 1 lcq1271 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1274 : lcUAtom 64 7 1 lcq1271 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1275 : lcUAtom 64 7 1 lcq1271 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1276 : lcUAtom 64 7 1 lcq1271 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1277 : lcUAtom 64 7 1 lcq1271 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1278 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: lcPin0 :: ((lcStock231.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1271 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1272 (ec lcq1273 (ec lcq1274 (ec lcq1275 (ec lcq1276 (ec lcq1277 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1279 : lcUBinaryAt 64 8 1 lcStock231 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1278]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1280 : lcUAtom 64 8 1 lcStock231 lcPin0 = false := by
  apply lcUAtomSplit lcq1242
  exact (ec (by decide +kernel) (ec lcq1251 (ec lcq1260 (ec lcq1261 (ec lcq1270 (ec lcq1279 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1281 : lcUUnaryAt 64 8 1 lcStock231 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1282 : lcUBinaryAt 64 8 1 lcStock231 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1283 : lcUBinaryAt 64 8 1 lcStock231 lcPin1 lcPin5 = false := by decide +kernel

def lcq1284 : List Nat := [(lcPin1 ||| lcPin6), lcPin0, lcPin2, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1285 : lcUAtom 64 7 1 lcq1284 (lcPin1 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1286 : lcUAtom 64 7 1 lcq1284 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1287 : lcUAtom 64 7 1 lcq1284 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1288 : lcUAtom 64 7 1 lcq1284 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1289 : lcUAtom 64 7 1 lcq1284 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1290 : lcUFast 64 8 1 ((lcPin1 ||| lcPin6) :: ((lcStock231.erase lcPin1).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1284 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1285 (ec lcq1286 (ec lcq1287 (ec lcq1288 (ec lcq1289 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1291 : lcUFast 64 8 1 ((lcPin1 ||| lcPin6) :: lcPin1 :: ((lcStock231.erase lcPin1).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1292 : lcUFast 64 8 1 ((lcPin1 ||| lcPin6) :: lcPin6 :: ((lcStock231.erase lcPin1).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1293 : lcUBinaryAt 64 8 1 lcStock231 lcPin1 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1290, lcq1291, lcq1292]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1294 : lcUBinaryAt 64 8 1 lcStock231 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1295 : lcUAtom 64 8 1 lcStock231 lcPin1 = false := by
  apply lcUAtomSplit lcq1281
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1282 (ec lcq1283 (ec lcq1293 (ec lcq1294 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1296 : lcUUnaryAt 64 8 1 lcStock231 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1297 : lcUBinaryAt 64 8 1 lcStock231 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1298 : lcUBinaryAt 64 8 1 lcStock231 lcPin2 lcPin6 = false := by decide +kernel

def lcq1299 : List Nat := [(lcPin2 ||| lcPin7), lcPin0, lcPin1, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1300 : lcUAtom 64 7 1 lcq1299 (lcPin2 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1301 : lcUAtom 64 7 1 lcq1299 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1302 : lcUAtom 64 7 1 lcq1299 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1303 : lcUAtom 64 7 1 lcq1299 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1304 : lcUAtom 64 7 1 lcq1299 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1305 : lcUFast 64 8 1 ((lcPin2 ||| lcPin7) :: ((lcStock231.erase lcPin2).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1299 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1300 (ec lcq1301 (ec lcq1302 (ec lcq1303 (ec lcq1304 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1306 : lcUFast 64 8 1 ((lcPin2 ||| lcPin7) :: lcPin2 :: ((lcStock231.erase lcPin2).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1307 : lcUFast 64 8 1 ((lcPin2 ||| lcPin7) :: lcPin7 :: ((lcStock231.erase lcPin2).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1308 : lcUBinaryAt 64 8 1 lcStock231 lcPin2 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1305, lcq1306, lcq1307]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1309 : lcUAtom 64 8 1 lcStock231 lcPin2 = false := by
  apply lcUAtomSplit lcq1296
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1297 (ec lcq1298 (ec lcq1308 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1310 : lcUUnaryAt 64 8 1 lcStock231 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1311 : lcUBinaryAt 64 8 1 lcStock231 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1312 : lcUBinaryAt 64 8 1 lcStock231 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1313 : lcUAtom 64 8 1 lcStock231 lcPin5 = false := by
  apply lcUAtomSplit lcq1310
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1311 (ec lcq1312 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1314 : lcUAtom 64 8 1 lcStock231 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1315 : lcUAtom 64 8 1 lcStock231 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed231n1 : lcUFast 64 9 1 lcStock231 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1280 (ec lcq1295 (ec lcq1309 (ec lcq1313 (ec lcq1314 (ec lcq1315 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1316 : lcUUnaryAt 64 8 2 lcStock231 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1317 : lcUBinaryAt 64 8 2 lcStock231 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1318 : lcUBinaryAt 64 8 2 lcStock231 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1319 : lcUBinaryAt 64 8 2 lcStock231 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1320 : lcUBinaryAt 64 8 2 lcStock231 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1321 : lcUBinaryAt 64 8 2 lcStock231 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1322 : lcUAtom 64 8 2 lcStock231 lcPin0 = false := by
  apply lcUAtomSplit lcq1316
  exact (ec (by decide +kernel) (ec lcq1317 (ec lcq1318 (ec lcq1319 (ec lcq1320 (ec lcq1321 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1323 : lcUUnaryAt 64 8 2 lcStock231 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1324 : lcUBinaryAt 64 8 2 lcStock231 lcPin1 lcPin2 = false := by decide +kernel

def lcq1325 : List Nat := [(lcPin1 ||| lcPin6), lcPin0, lcPin2, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1326 : lcUAtom 64 7 2 lcq1325 (lcPin1 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1327 : lcUAtom 64 7 2 lcq1325 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1328 : lcUAtom 64 7 2 lcq1325 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1329 : lcUAtom 64 7 2 lcq1325 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1330 : lcUAtom 64 7 2 lcq1325 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1331 : lcUFast 64 8 2 ((lcPin1 ||| lcPin6) :: ((lcStock231.erase lcPin1).erase lcPin6)) = false := by
  change lcUFast 64 8 2 lcq1325 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1326 (ec lcq1327 (ec lcq1328 (ec lcq1329 (ec lcq1330 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1332 : lcUBinaryAt 64 8 2 lcStock231 lcPin1 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1331]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1333 : lcUAtom 64 8 2 lcStock231 lcPin1 = false := by
  apply lcUAtomSplit lcq1323
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1324 (ec (by decide +kernel) (ec lcq1332 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1334 : lcUUnaryAt 64 8 2 lcStock231 lcPin2 = false := by decide +kernel

def lcq1335 : List Nat := [(lcPin2 ||| lcPin7), lcPin0, lcPin1, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1336 : lcUAtom 64 7 2 lcq1335 (lcPin2 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1337 : lcUAtom 64 7 2 lcq1335 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1338 : lcUAtom 64 7 2 lcq1335 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1339 : lcUAtom 64 7 2 lcq1335 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1340 : lcUAtom 64 7 2 lcq1335 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1341 : lcUFast 64 8 2 ((lcPin2 ||| lcPin7) :: ((lcStock231.erase lcPin2).erase lcPin7)) = false := by
  change lcUFast 64 8 2 lcq1335 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1336 (ec lcq1337 (ec lcq1338 (ec lcq1339 (ec lcq1340 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1342 : lcUBinaryAt 64 8 2 lcStock231 lcPin2 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1341]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1343 : lcUAtom 64 8 2 lcStock231 lcPin2 = false := by
  apply lcUAtomSplit lcq1334
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1342 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1344 : lcUUnaryAt 64 8 2 lcStock231 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1345 : lcUBinaryAt 64 8 2 lcStock231 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1346 : lcUBinaryAt 64 8 2 lcStock231 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1347 : lcUAtom 64 8 2 lcStock231 lcPin5 = false := by
  apply lcUAtomSplit lcq1344
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1345 (ec lcq1346 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1348 : lcUAtom 64 8 2 lcStock231 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1349 : lcUAtom 64 8 2 lcStock231 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed231n2 : lcUFast 64 9 2 lcStock231 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1322 (ec lcq1333 (ec lcq1343 (ec lcq1347 (ec lcq1348 (ec lcq1349 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1350 : lcUAtom 64 8 3 lcStock231 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1351 : lcUAtom 64 8 3 lcStock231 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1352 : lcUAtom 64 8 3 lcStock231 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1353 : lcUAtom 64 8 3 lcStock231 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1354 : lcUAtom 64 8 3 lcStock231 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1355 : lcUAtom 64 8 3 lcStock231 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed231n3 : lcUFast 64 9 3 lcStock231 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1350 (ec lcq1351 (ec lcq1352 (ec lcq1353 (ec lcq1354 (ec lcq1355 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed231n4 : lcUFast 64 9 4 lcStock231 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1356 : lcUUnaryAt 64 8 1 lcStock235 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1357 : lcUBinaryAt 64 8 1 lcStock235 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1358 : lcUBinaryAt 64 8 1 lcStock235 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1359 : lcUBinaryAt 64 8 1 lcStock235 lcPin0 lcPin5 = false := by decide +kernel

def lcq1360 : List Nat := [(lcPin0 ||| lcPin6), lcPin1, lcPin3, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1361 : lcUAtom 64 7 1 lcq1360 (lcPin0 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1362 : lcUAtom 64 7 1 lcq1360 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1363 : lcUAtom 64 7 1 lcq1360 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1364 : lcUAtom 64 7 1 lcq1360 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1365 : lcUAtom 64 7 1 lcq1360 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1366 : lcUFast 64 8 1 ((lcPin0 ||| lcPin6) :: ((lcStock235.erase lcPin0).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1360 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1361 (ec lcq1362 (ec lcq1363 (ec lcq1364 (ec lcq1365 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1367 : lcUBinaryAt 64 8 1 lcStock235 lcPin0 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1366]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1368 : lcUBinaryAt 64 8 1 lcStock235 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1369 : lcUAtom 64 8 1 lcStock235 lcPin0 = false := by
  apply lcUAtomSplit lcq1356
  exact (ec (by decide +kernel) (ec lcq1357 (ec lcq1358 (ec lcq1359 (ec lcq1367 (ec lcq1368 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1370 : lcUUnaryAt 64 8 1 lcStock235 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1371 : lcUFast 64 8 1 ((lcPin1 ||| lcPin3) :: lcPin1 :: ((lcStock235.erase lcPin1).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1372 : lcUFast 64 8 1 ((lcPin1 ||| lcPin3) :: lcPin3 :: ((lcStock235.erase lcPin1).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1373 : lcUBinaryAt 64 8 1 lcStock235 lcPin1 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1371, lcq1372]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1374 : lcUBinaryAt 64 8 1 lcStock235 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1375 : lcUBinaryAt 64 8 1 lcStock235 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1376 : lcUBinaryAt 64 8 1 lcStock235 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1377 : lcUAtom 64 8 1 lcStock235 lcPin1 = false := by
  apply lcUAtomSplit lcq1370
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1373 (ec lcq1374 (ec lcq1375 (ec lcq1376 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1378 : lcUAtom 64 8 1 lcStock235 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1379 : lcUUnaryAt 64 8 1 lcStock235 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1380 : lcUBinaryAt 64 8 1 lcStock235 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1381 : lcUBinaryAt 64 8 1 lcStock235 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1382 : lcUFast 64 8 1 ((lcPin5 ||| lcPin7) :: lcPin5 :: ((lcStock235.erase lcPin5).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1383 : lcUFast 64 8 1 ((lcPin5 ||| lcPin7) :: lcPin7 :: ((lcStock235.erase lcPin5).erase lcPin7)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1384 : lcUBinaryAt 64 8 1 lcStock235 lcPin5 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1382, lcq1383]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1385 : lcUAtom 64 8 1 lcStock235 lcPin5 = false := by
  apply lcUAtomSplit lcq1379
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1380 (ec (by decide +kernel) (ec lcq1381 (ec lcq1384 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1386 : lcUUnaryAt 64 8 1 lcStock235 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1387 : lcUBinaryAt 64 8 1 lcStock235 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1388 : lcUBinaryAt 64 8 1 lcStock235 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1389 : lcUAtom 64 8 1 lcStock235 lcPin6 = false := by
  apply lcUAtomSplit lcq1386
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1387 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1388 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1390 : lcUAtom 64 8 1 lcStock235 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed235n1 : lcUFast 64 9 1 lcStock235 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1369 (ec lcq1377 (ec lcq1378 (ec lcq1385 (ec lcq1389 (ec lcq1390 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1391 : lcUUnaryAt 64 8 2 lcStock235 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1392 : lcUBinaryAt 64 8 2 lcStock235 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1393 : lcUBinaryAt 64 8 2 lcStock235 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1394 : lcUBinaryAt 64 8 2 lcStock235 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1395 : lcUBinaryAt 64 8 2 lcStock235 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1396 : lcUAtom 64 8 2 lcStock235 lcPin0 = false := by
  apply lcUAtomSplit lcq1391
  exact (ec (by decide +kernel) (ec lcq1392 (ec lcq1393 (ec (by decide +kernel) (ec lcq1394 (ec lcq1395 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1397 : lcUUnaryAt 64 8 2 lcStock235 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1398 : lcUBinaryAt 64 8 2 lcStock235 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1399 : lcUBinaryAt 64 8 2 lcStock235 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1400 : lcUBinaryAt 64 8 2 lcStock235 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1401 : lcUAtom 64 8 2 lcStock235 lcPin1 = false := by
  apply lcUAtomSplit lcq1397
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1398 (ec lcq1399 (ec lcq1400 (ec (by decide +kernel) en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1402 : lcUAtom 64 8 2 lcStock235 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1403 : lcUAtom 64 8 2 lcStock235 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1404 : lcUAtom 64 8 2 lcStock235 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1405 : lcUAtom 64 8 2 lcStock235 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed235n2 : lcUFast 64 9 2 lcStock235 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1396 (ec lcq1401 (ec lcq1402 (ec lcq1403 (ec lcq1404 (ec lcq1405 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed235n3 : lcUFast 64 9 3 lcStock235 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed235n4 : lcUFast 64 9 4 lcStock235 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1406 : lcUUnaryAt 64 8 1 lcStock237 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1407 : lcUBinaryAt 64 8 1 lcStock237 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1408 : lcUBinaryAt 64 8 1 lcStock237 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1409 : lcUBinaryAt 64 8 1 lcStock237 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1410 : lcUBinaryAt 64 8 1 lcStock237 lcPin0 lcPin6 = false := by decide +kernel

def lcq1411 : List Nat := [(lcPin0 ||| lcPin7), lcPin2, lcPin3, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1412 : lcUAtom 64 7 1 lcq1411 (lcPin0 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1413 : lcUAtom 64 7 1 lcq1411 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1414 : lcUAtom 64 7 1 lcq1411 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1415 : lcUAtom 64 7 1 lcq1411 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1416 : lcUAtom 64 7 1 lcq1411 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1417 : lcUFast 64 8 1 ((lcPin0 ||| lcPin7) :: ((lcStock237.erase lcPin0).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1411 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1412 (ec lcq1413 (ec lcq1414 (ec lcq1415 (ec lcq1416 en)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1418 : lcUBinaryAt 64 8 1 lcStock237 lcPin0 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1417]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1419 : lcUAtom 64 8 1 lcStock237 lcPin0 = false := by
  apply lcUAtomSplit lcq1406
  exact (ec (by decide +kernel) (ec lcq1407 (ec lcq1408 (ec lcq1409 (ec lcq1410 (ec lcq1418 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1420 : lcUUnaryAt 64 8 1 lcStock237 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1421 : lcUFast 64 8 1 ((lcPin2 ||| lcPin3) :: lcPin2 :: ((lcStock237.erase lcPin2).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1422 : lcUFast 64 8 1 ((lcPin2 ||| lcPin3) :: lcPin3 :: ((lcStock237.erase lcPin2).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1423 : lcUBinaryAt 64 8 1 lcStock237 lcPin2 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1421, lcq1422]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1424 : lcUBinaryAt 64 8 1 lcStock237 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1425 : lcUBinaryAt 64 8 1 lcStock237 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1426 : lcUBinaryAt 64 8 1 lcStock237 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1427 : lcUAtom 64 8 1 lcStock237 lcPin2 = false := by
  apply lcUAtomSplit lcq1420
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1423 (ec lcq1424 (ec lcq1425 (ec lcq1426 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1428 : lcUAtom 64 8 1 lcStock237 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1429 : lcUUnaryAt 64 8 1 lcStock237 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1430 : lcUBinaryAt 64 8 1 lcStock237 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1431 : lcUFast 64 8 1 ((lcPin5 ||| lcPin6) :: lcPin5 :: ((lcStock237.erase lcPin5).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1432 : lcUFast 64 8 1 ((lcPin5 ||| lcPin6) :: lcPin6 :: ((lcStock237.erase lcPin5).erase lcPin6)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1433 : lcUBinaryAt 64 8 1 lcStock237 lcPin5 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1431, lcq1432]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1434 : lcUBinaryAt 64 8 1 lcStock237 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1435 : lcUAtom 64 8 1 lcStock237 lcPin5 = false := by
  apply lcUAtomSplit lcq1429
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1430 (ec (by decide +kernel) (ec lcq1433 (ec lcq1434 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1436 : lcUUnaryAt 64 8 1 lcStock237 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1437 : lcUBinaryAt 64 8 1 lcStock237 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1438 : lcUBinaryAt 64 8 1 lcStock237 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1439 : lcUAtom 64 8 1 lcStock237 lcPin6 = false := by
  apply lcUAtomSplit lcq1436
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1437 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1438 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1440 : lcUAtom 64 8 1 lcStock237 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed237n1 : lcUFast 64 9 1 lcStock237 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1419 (ec lcq1427 (ec lcq1428 (ec lcq1435 (ec lcq1439 (ec lcq1440 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1441 : lcUUnaryAt 64 8 2 lcStock237 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1442 : lcUBinaryAt 64 8 2 lcStock237 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1443 : lcUBinaryAt 64 8 2 lcStock237 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1444 : lcUBinaryAt 64 8 2 lcStock237 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1445 : lcUBinaryAt 64 8 2 lcStock237 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1446 : lcUAtom 64 8 2 lcStock237 lcPin0 = false := by
  apply lcUAtomSplit lcq1441
  exact (ec (by decide +kernel) (ec lcq1442 (ec lcq1443 (ec (by decide +kernel) (ec lcq1444 (ec lcq1445 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1447 : lcUUnaryAt 64 8 2 lcStock237 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1448 : lcUBinaryAt 64 8 2 lcStock237 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1449 : lcUBinaryAt 64 8 2 lcStock237 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1450 : lcUBinaryAt 64 8 2 lcStock237 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1451 : lcUAtom 64 8 2 lcStock237 lcPin2 = false := by
  apply lcUAtomSplit lcq1447
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1448 (ec lcq1449 (ec (by decide +kernel) (ec lcq1450 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1452 : lcUAtom 64 8 2 lcStock237 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1453 : lcUAtom 64 8 2 lcStock237 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1454 : lcUAtom 64 8 2 lcStock237 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1455 : lcUAtom 64 8 2 lcStock237 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed237n2 : lcUFast 64 9 2 lcStock237 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1446 (ec lcq1451 (ec lcq1452 (ec lcq1453 (ec lcq1454 (ec lcq1455 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed237n3 : lcUFast 64 9 3 lcStock237 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed237n4 : lcUFast 64 9 4 lcStock237 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1456 : lcUUnaryAt 64 8 1 lcStock238 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1457 : lcUBinaryAt 64 8 1 lcStock238 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1458 : lcUBinaryAt 64 8 1 lcStock238 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1459 : lcUBinaryAt 64 8 1 lcStock238 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1460 : lcUBinaryAt 64 8 1 lcStock238 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1461 : lcUBinaryAt 64 8 1 lcStock238 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1462 : lcUAtom 64 8 1 lcStock238 lcPin1 = false := by
  apply lcUAtomSplit lcq1456
  exact (ec (by decide +kernel) (ec lcq1457 (ec lcq1458 (ec lcq1459 (ec lcq1460 (ec lcq1461 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1463 : lcUUnaryAt 64 8 1 lcStock238 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1464 : lcUBinaryAt 64 8 1 lcStock238 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1465 : lcUBinaryAt 64 8 1 lcStock238 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1466 : lcUBinaryAt 64 8 1 lcStock238 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1467 : lcUBinaryAt 64 8 1 lcStock238 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1468 : lcUAtom 64 8 1 lcStock238 lcPin2 = false := by
  apply lcUAtomSplit lcq1463
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1464 (ec lcq1465 (ec lcq1466 (ec lcq1467 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1469 : lcUAtom 64 8 1 lcStock238 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1470 : lcUUnaryAt 64 8 1 lcStock238 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1471 : lcUBinaryAt 64 8 1 lcStock238 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1472 : lcUBinaryAt 64 8 1 lcStock238 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1473 : lcUBinaryAt 64 8 1 lcStock238 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1474 : lcUAtom 64 8 1 lcStock238 lcPin5 = false := by
  apply lcUAtomSplit lcq1470
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1471 (ec (by decide +kernel) (ec lcq1472 (ec lcq1473 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1475 : lcUAtom 64 8 1 lcStock238 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1476 : lcUAtom 64 8 1 lcStock238 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed238n1 : lcUFast 64 9 1 lcStock238 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1462 (ec lcq1468 (ec lcq1469 (ec lcq1474 (ec lcq1475 (ec lcq1476 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1477 : lcUAtom 64 8 2 lcStock238 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1478 : lcUAtom 64 8 2 lcStock238 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1479 : lcUAtom 64 8 2 lcStock238 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1480 : lcUAtom 64 8 2 lcStock238 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1481 : lcUAtom 64 8 2 lcStock238 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1482 : lcUAtom 64 8 2 lcStock238 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed238n2 : lcUFast 64 9 2 lcStock238 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1477 (ec lcq1478 (ec lcq1479 (ec lcq1480 (ec lcq1481 (ec lcq1482 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed238n3 : lcUFast 64 9 3 lcStock238 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed238n4 : lcUFast 64 9 4 lcStock238 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1483 : lcUUnaryAt 64 8 1 lcStock239 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1484 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1485 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1486 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1487 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1488 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1489 : lcUBinaryAt 64 8 1 lcStock239 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1490 : lcUAtom 64 8 1 lcStock239 lcPin0 = false := by
  apply lcUAtomSplit lcq1483
  exact (ec (by decide +kernel) (ec lcq1484 (ec lcq1485 (ec lcq1486 (ec lcq1487 (ec lcq1488 (ec lcq1489 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1491 : lcUUnaryAt 64 8 1 lcStock239 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1492 : lcUBinaryAt 64 8 1 lcStock239 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1493 : lcUBinaryAt 64 8 1 lcStock239 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1494 : lcUBinaryAt 64 8 1 lcStock239 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1495 : lcUBinaryAt 64 8 1 lcStock239 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1496 : lcUBinaryAt 64 8 1 lcStock239 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1497 : lcUAtom 64 8 1 lcStock239 lcPin1 = false := by
  apply lcUAtomSplit lcq1491
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1492 (ec lcq1493 (ec lcq1494 (ec lcq1495 (ec lcq1496 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1498 : lcUUnaryAt 64 8 1 lcStock239 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1499 : lcUBinaryAt 64 8 1 lcStock239 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1500 : lcUBinaryAt 64 8 1 lcStock239 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1501 : lcUBinaryAt 64 8 1 lcStock239 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1502 : lcUBinaryAt 64 8 1 lcStock239 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1503 : lcUAtom 64 8 1 lcStock239 lcPin2 = false := by
  apply lcUAtomSplit lcq1498
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1499 (ec lcq1500 (ec lcq1501 (ec lcq1502 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1504 : lcUAtom 64 8 1 lcStock239 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1505 : lcUAtom 64 8 1 lcStock239 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1506 : lcUAtom 64 8 1 lcStock239 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1507 : lcUAtom 64 8 1 lcStock239 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed239n1 : lcUFast 64 9 1 lcStock239 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1490 (ec lcq1497 (ec lcq1503 (ec lcq1504 (ec lcq1505 (ec lcq1506 (ec lcq1507 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed239n2 : lcUFast 64 9 2 lcStock239 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed239n3 : lcUFast 64 9 3 lcStock239 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1508 : lcUUnaryAt 64 8 1 lcStock247 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1509 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1510 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1511 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin4 = false := by decide +kernel

def lcq1512 : List Nat := [(lcPin0 ||| lcPin5), lcPin1, lcPin2, lcPin4, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1513 : lcUAtom 64 7 1 lcq1512 (lcPin0 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1514 : lcUAtom 64 7 1 lcq1512 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1515 : lcUAtom 64 7 1 lcq1512 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1516 : lcUAtom 64 7 1 lcq1512 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1517 : lcUAtom 64 7 1 lcq1512 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1518 : lcUAtom 64 7 1 lcq1512 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1519 : lcUFast 64 8 1 ((lcPin0 ||| lcPin5) :: ((lcStock247.erase lcPin0).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq1512 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1513 (ec lcq1514 (ec lcq1515 (ec lcq1516 (ec lcq1517 (ec lcq1518 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1520 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1519]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1521 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1522 : lcUBinaryAt 64 8 1 lcStock247 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1523 : lcUAtom 64 8 1 lcStock247 lcPin0 = false := by
  apply lcUAtomSplit lcq1508
  exact (ec (by decide +kernel) (ec lcq1509 (ec lcq1510 (ec lcq1511 (ec lcq1520 (ec lcq1521 (ec lcq1522 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1524 : lcUUnaryAt 64 8 1 lcStock247 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1525 : lcUBinaryAt 64 8 1 lcStock247 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1526 : lcUBinaryAt 64 8 1 lcStock247 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1527 : lcUBinaryAt 64 8 1 lcStock247 lcPin1 lcPin5 = false := by decide +kernel

def lcq1528 : List Nat := [(lcPin1 ||| lcPin6), lcPin0, lcPin2, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1529 : lcUAtom 64 7 1 lcq1528 (lcPin1 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1530 : lcUAtom 64 7 1 lcq1528 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1531 : lcUAtom 64 7 1 lcq1528 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1532 : lcUAtom 64 7 1 lcq1528 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1533 : lcUAtom 64 7 1 lcq1528 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1534 : lcUAtom 64 7 1 lcq1528 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1535 : lcUFast 64 8 1 ((lcPin1 ||| lcPin6) :: ((lcStock247.erase lcPin1).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1528 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1529 (ec lcq1530 (ec lcq1531 (ec lcq1532 (ec lcq1533 (ec lcq1534 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1536 : lcUBinaryAt 64 8 1 lcStock247 lcPin1 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1535]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1537 : lcUBinaryAt 64 8 1 lcStock247 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1538 : lcUAtom 64 8 1 lcStock247 lcPin1 = false := by
  apply lcUAtomSplit lcq1524
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1525 (ec lcq1526 (ec lcq1527 (ec lcq1536 (ec lcq1537 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1539 : lcUUnaryAt 64 8 1 lcStock247 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1540 : lcUBinaryAt 64 8 1 lcStock247 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1541 : lcUBinaryAt 64 8 1 lcStock247 lcPin2 lcPin6 = false := by decide +kernel

def lcq1542 : List Nat := [(lcPin2 ||| lcPin7), lcPin0, lcPin1, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1543 : lcUAtom 64 7 1 lcq1542 (lcPin2 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1544 : lcUAtom 64 7 1 lcq1542 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1545 : lcUAtom 64 7 1 lcq1542 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1546 : lcUAtom 64 7 1 lcq1542 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1547 : lcUAtom 64 7 1 lcq1542 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1548 : lcUAtom 64 7 1 lcq1542 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1549 : lcUFast 64 8 1 ((lcPin2 ||| lcPin7) :: ((lcStock247.erase lcPin2).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1542 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1543 (ec lcq1544 (ec lcq1545 (ec lcq1546 (ec lcq1547 (ec lcq1548 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1550 : lcUBinaryAt 64 8 1 lcStock247 lcPin2 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1549]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1551 : lcUAtom 64 8 1 lcStock247 lcPin2 = false := by
  apply lcUAtomSplit lcq1539
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1540 (ec lcq1541 (ec lcq1550 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1552 : lcUAtom 64 8 1 lcStock247 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1553 : lcUAtom 64 8 1 lcStock247 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1554 : lcUAtom 64 8 1 lcStock247 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1555 : lcUAtom 64 8 1 lcStock247 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed247n1 : lcUFast 64 9 1 lcStock247 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1523 (ec lcq1538 (ec lcq1551 (ec lcq1552 (ec lcq1553 (ec lcq1554 (ec lcq1555 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1556 : lcUAtom 64 8 2 lcStock247 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1557 : lcUAtom 64 8 2 lcStock247 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1558 : lcUAtom 64 8 2 lcStock247 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1559 : lcUAtom 64 8 2 lcStock247 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1560 : lcUAtom 64 8 2 lcStock247 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1561 : lcUAtom 64 8 2 lcStock247 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1562 : lcUAtom 64 8 2 lcStock247 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed247n2 : lcUFast 64 9 2 lcStock247 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1556 (ec lcq1557 (ec lcq1558 (ec lcq1559 (ec lcq1560 (ec lcq1561 (ec lcq1562 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed247n3 : lcUFast 64 9 3 lcStock247 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1563 : lcUUnaryAt 64 8 1 lcStock251 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1564 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1565 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1566 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1567 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1568 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1569 : lcUBinaryAt 64 8 1 lcStock251 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1570 : lcUAtom 64 8 1 lcStock251 lcPin0 = false := by
  apply lcUAtomSplit lcq1563
  exact (ec (by decide +kernel) (ec lcq1564 (ec lcq1565 (ec lcq1566 (ec lcq1567 (ec lcq1568 (ec lcq1569 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1571 : lcUUnaryAt 64 8 1 lcStock251 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1572 : lcUBinaryAt 64 8 1 lcStock251 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1573 : lcUBinaryAt 64 8 1 lcStock251 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1574 : lcUBinaryAt 64 8 1 lcStock251 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1575 : lcUBinaryAt 64 8 1 lcStock251 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1576 : lcUBinaryAt 64 8 1 lcStock251 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1577 : lcUAtom 64 8 1 lcStock251 lcPin1 = false := by
  apply lcUAtomSplit lcq1571
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1572 (ec lcq1573 (ec lcq1574 (ec lcq1575 (ec lcq1576 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1578 : lcUAtom 64 8 1 lcStock251 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1579 : lcUAtom 64 8 1 lcStock251 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1580 : lcUAtom 64 8 1 lcStock251 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1581 : lcUAtom 64 8 1 lcStock251 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1582 : lcUAtom 64 8 1 lcStock251 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed251n1 : lcUFast 64 9 1 lcStock251 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1570 (ec lcq1577 (ec lcq1578 (ec lcq1579 (ec lcq1580 (ec lcq1581 (ec lcq1582 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1583 : lcUAtom 64 8 2 lcStock251 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1584 : lcUAtom 64 8 2 lcStock251 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1585 : lcUAtom 64 8 2 lcStock251 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1586 : lcUAtom 64 8 2 lcStock251 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1587 : lcUAtom 64 8 2 lcStock251 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1588 : lcUAtom 64 8 2 lcStock251 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1589 : lcUAtom 64 8 2 lcStock251 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed251n2 : lcUFast 64 9 2 lcStock251 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1583 (ec lcq1584 (ec lcq1585 (ec lcq1586 (ec lcq1587 (ec lcq1588 (ec lcq1589 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed251n3 : lcUFast 64 9 3 lcStock251 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1590 : lcUUnaryAt 64 8 1 lcStock253 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1591 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1592 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1593 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1594 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1595 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1596 : lcUBinaryAt 64 8 1 lcStock253 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1597 : lcUAtom 64 8 1 lcStock253 lcPin0 = false := by
  apply lcUAtomSplit lcq1590
  exact (ec (by decide +kernel) (ec lcq1591 (ec lcq1592 (ec lcq1593 (ec lcq1594 (ec lcq1595 (ec lcq1596 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1598 : lcUUnaryAt 64 8 1 lcStock253 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1599 : lcUBinaryAt 64 8 1 lcStock253 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1600 : lcUBinaryAt 64 8 1 lcStock253 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1601 : lcUBinaryAt 64 8 1 lcStock253 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1602 : lcUBinaryAt 64 8 1 lcStock253 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1603 : lcUAtom 64 8 1 lcStock253 lcPin2 = false := by
  apply lcUAtomSplit lcq1598
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1599 (ec (by decide +kernel) (ec lcq1600 (ec lcq1601 (ec lcq1602 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1604 : lcUAtom 64 8 1 lcStock253 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1605 : lcUUnaryAt 64 8 1 lcStock253 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1606 : lcUBinaryAt 64 8 1 lcStock253 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1607 : lcUBinaryAt 64 8 1 lcStock253 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1608 : lcUBinaryAt 64 8 1 lcStock253 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1609 : lcUBinaryAt 64 8 1 lcStock253 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1610 : lcUBinaryAt 64 8 1 lcStock253 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1611 : lcUAtom 64 8 1 lcStock253 lcPin4 = false := by
  apply lcUAtomSplit lcq1605
  exact (ec (by decide +kernel) (ec lcq1606 (ec lcq1607 (ec (by decide +kernel) (ec lcq1608 (ec lcq1609 (ec lcq1610 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1612 : lcUAtom 64 8 1 lcStock253 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1613 : lcUUnaryAt 64 8 1 lcStock253 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1614 : lcUBinaryAt 64 8 1 lcStock253 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1615 : lcUBinaryAt 64 8 1 lcStock253 lcPin6 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1616 : lcUAtom 64 8 1 lcStock253 lcPin6 = false := by
  apply lcUAtomSplit lcq1613
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1614 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1615 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1617 : lcUAtom 64 8 1 lcStock253 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed253n1 : lcUFast 64 9 1 lcStock253 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1597 (ec lcq1603 (ec lcq1604 (ec lcq1611 (ec lcq1612 (ec lcq1616 (ec lcq1617 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1618 : lcUAtom 64 8 2 lcStock253 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1619 : lcUAtom 64 8 2 lcStock253 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1620 : lcUAtom 64 8 2 lcStock253 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1621 : lcUAtom 64 8 2 lcStock253 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1622 : lcUAtom 64 8 2 lcStock253 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1623 : lcUAtom 64 8 2 lcStock253 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1624 : lcUAtom 64 8 2 lcStock253 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed253n2 : lcUFast 64 9 2 lcStock253 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1618 (ec lcq1619 (ec lcq1620 (ec lcq1621 (ec lcq1622 (ec lcq1623 (ec lcq1624 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed253n3 : lcUFast 64 9 3 lcStock253 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1625 : lcUUnaryAt 64 8 1 lcStock254 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1626 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1627 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1628 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1629 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1630 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1631 : lcUBinaryAt 64 8 1 lcStock254 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1632 : lcUAtom 64 8 1 lcStock254 lcPin1 = false := by
  apply lcUAtomSplit lcq1625
  exact (ec (by decide +kernel) (ec lcq1626 (ec lcq1627 (ec lcq1628 (ec lcq1629 (ec lcq1630 (ec lcq1631 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1633 : lcUUnaryAt 64 8 1 lcStock254 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1634 : lcUBinaryAt 64 8 1 lcStock254 lcPin2 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1635 : lcUBinaryAt 64 8 1 lcStock254 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1636 : lcUBinaryAt 64 8 1 lcStock254 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1637 : lcUBinaryAt 64 8 1 lcStock254 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1638 : lcUAtom 64 8 1 lcStock254 lcPin2 = false := by
  apply lcUAtomSplit lcq1633
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1634 (ec (by decide +kernel) (ec lcq1635 (ec lcq1636 (ec lcq1637 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1639 : lcUAtom 64 8 1 lcStock254 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1640 : lcUUnaryAt 64 8 1 lcStock254 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1641 : lcUBinaryAt 64 8 1 lcStock254 lcPin4 lcPin2 = false := by decide +kernel

def lcq1642 : List Nat := [(lcPin4 ||| lcPin3), lcPin1, lcPin2, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1643 : lcUAtom 64 7 1 lcq1642 (lcPin4 ||| lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1644 : lcUAtom 64 7 1 lcq1642 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1645 : lcUAtom 64 7 1 lcq1642 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1646 : lcUAtom 64 7 1 lcq1642 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1647 : lcUAtom 64 7 1 lcq1642 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1648 : lcUAtom 64 7 1 lcq1642 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1649 : lcUFast 64 8 1 ((lcPin4 ||| lcPin3) :: ((lcStock254.erase lcPin4).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1642 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1643 (ec lcq1644 (ec lcq1645 (ec lcq1646 (ec lcq1647 (ec lcq1648 en))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1650 : lcUBinaryAt 64 8 1 lcStock254 lcPin4 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1649]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1651 : lcUBinaryAt 64 8 1 lcStock254 lcPin4 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1652 : lcUBinaryAt 64 8 1 lcStock254 lcPin4 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1653 : lcUBinaryAt 64 8 1 lcStock254 lcPin4 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1654 : lcUAtom 64 8 1 lcStock254 lcPin4 = false := by
  apply lcUAtomSplit lcq1640
  exact (ec (by decide +kernel) (ec lcq1641 (ec lcq1650 (ec (by decide +kernel) (ec lcq1651 (ec lcq1652 (ec lcq1653 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1655 : lcUUnaryAt 64 8 1 lcStock254 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1656 : lcUBinaryAt 64 8 1 lcStock254 lcPin5 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1657 : lcUBinaryAt 64 8 1 lcStock254 lcPin5 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1658 : lcUBinaryAt 64 8 1 lcStock254 lcPin5 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1659 : lcUAtom 64 8 1 lcStock254 lcPin5 = false := by
  apply lcUAtomSplit lcq1655
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1656 (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1657 (ec lcq1658 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1660 : lcUAtom 64 8 1 lcStock254 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1661 : lcUAtom 64 8 1 lcStock254 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed254n1 : lcUFast 64 9 1 lcStock254 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1632 (ec lcq1638 (ec lcq1639 (ec lcq1654 (ec lcq1659 (ec lcq1660 (ec lcq1661 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1662 : lcUAtom 64 8 2 lcStock254 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1663 : lcUAtom 64 8 2 lcStock254 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1664 : lcUAtom 64 8 2 lcStock254 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1665 : lcUAtom 64 8 2 lcStock254 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1666 : lcUAtom 64 8 2 lcStock254 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1667 : lcUAtom 64 8 2 lcStock254 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1668 : lcUAtom 64 8 2 lcStock254 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed254n2 : lcUFast 64 9 2 lcStock254 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1662 (ec lcq1663 (ec lcq1664 (ec lcq1665 (ec lcq1666 (ec lcq1667 (ec lcq1668 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed254n3 : lcUFast 64 9 3 lcStock254 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1669 : lcUUnaryAt 64 8 1 lcStock255 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1670 : lcUBinaryAt 64 8 1 lcStock255 lcPin0 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1671 : lcUBinaryAt 64 8 1 lcStock255 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1672 : lcUFast 64 8 1 ((lcPin0 &&& lcPin5) :: lcPin5 :: ((lcStock255.erase lcPin0).erase lcPin5)) = false := by decide +kernel

def lcq1673 : List Nat := [(lcPin0 ||| lcPin5), lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1674 : lcUAtom 64 7 1 lcq1673 (lcPin0 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1675 : lcUUnaryAt 64 7 1 lcq1673 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1676 : lcUBinaryAt 64 7 1 lcq1673 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1677 : lcUBinaryAt 64 7 1 lcq1673 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1678 : lcUBinaryAt 64 7 1 lcq1673 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1679 : lcUAtom 64 7 1 lcq1673 lcPin1 = false := by
  apply lcUAtomSplit lcq1675
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1676 (ec lcq1677 (ec lcq1678 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1680 : lcUAtom 64 7 1 lcq1673 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1681 : lcUAtom 64 7 1 lcq1673 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1682 : lcUAtom 64 7 1 lcq1673 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1683 : lcUAtom 64 7 1 lcq1673 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1684 : lcUAtom 64 7 1 lcq1673 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1685 : lcUFast 64 8 1 ((lcPin0 ||| lcPin5) :: ((lcStock255.erase lcPin0).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq1673 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1674 (ec lcq1679 (ec lcq1680 (ec lcq1681 (ec lcq1682 (ec lcq1683 (ec lcq1684 en)))))))


def lcq1686 : List Nat := [(lcPin0 ||| lcPin5), lcPin5, lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1687 : lcUAtom 64 7 1 lcq1686 (lcPin0 ||| lcPin5) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1688 : lcUAtom 64 7 1 lcq1686 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1689 : lcUAtom 64 7 1 lcq1686 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1690 : lcUAtom 64 7 1 lcq1686 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1691 : lcUAtom 64 7 1 lcq1686 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1692 : lcUAtom 64 7 1 lcq1686 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1693 : lcUAtom 64 7 1 lcq1686 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1694 : lcUAtom 64 7 1 lcq1686 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1695 : lcUFast 64 8 1 ((lcPin0 ||| lcPin5) :: lcPin5 :: ((lcStock255.erase lcPin0).erase lcPin5)) = false := by
  change lcUFast 64 8 1 lcq1686 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1687 (ec lcq1688 (ec lcq1689 (ec lcq1690 (ec lcq1691 (ec lcq1692 (ec lcq1693 (ec lcq1694 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1696 : lcUBinaryAt 64 8 1 lcStock255 lcPin0 lcPin5 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1672, lcq1685, lcq1695]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1697 : lcUBinaryAt 64 8 1 lcStock255 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1698 : lcUBinaryAt 64 8 1 lcStock255 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1699 : lcUAtom 64 8 1 lcStock255 lcPin0 = false := by
  apply lcUAtomSplit lcq1669
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1670 (ec lcq1671 (ec lcq1696 (ec lcq1697 (ec lcq1698 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1700 : lcUUnaryAt 64 8 1 lcStock255 lcPin1 = false := by decide +kernel

def lcq1701 : List Nat := [(lcPin1 ||| lcPin4), lcPin0, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1702 : lcUAtom 64 7 1 lcq1701 (lcPin1 ||| lcPin4) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1703 : lcUAtom 64 7 1 lcq1701 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1704 : lcUAtom 64 7 1 lcq1701 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1705 : lcUAtom 64 7 1 lcq1701 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1706 : lcUAtom 64 7 1 lcq1701 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1707 : lcUAtom 64 7 1 lcq1701 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1708 : lcUAtom 64 7 1 lcq1701 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1709 : lcUFast 64 8 1 ((lcPin1 ||| lcPin4) :: ((lcStock255.erase lcPin1).erase lcPin4)) = false := by
  change lcUFast 64 8 1 lcq1701 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1702 (ec lcq1703 (ec lcq1704 (ec lcq1705 (ec lcq1706 (ec lcq1707 (ec lcq1708 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1710 : lcUBinaryAt 64 8 1 lcStock255 lcPin1 lcPin4 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1709]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1711 : lcUBinaryAt 64 8 1 lcStock255 lcPin1 lcPin5 = false := by decide +kernel

def lcq1712 : List Nat := [(lcPin1 ||| lcPin6), lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1713 : lcUAtom 64 7 1 lcq1712 (lcPin1 ||| lcPin6) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1714 : lcUAtom 64 7 1 lcq1712 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1715 : lcUAtom 64 7 1 lcq1712 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1716 : lcUAtom 64 7 1 lcq1712 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1717 : lcUAtom 64 7 1 lcq1712 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1718 : lcUAtom 64 7 1 lcq1712 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1719 : lcUAtom 64 7 1 lcq1712 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1720 : lcUFast 64 8 1 ((lcPin1 ||| lcPin6) :: ((lcStock255.erase lcPin1).erase lcPin6)) = false := by
  change lcUFast 64 8 1 lcq1712 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1713 (ec lcq1714 (ec lcq1715 (ec lcq1716 (ec lcq1717 (ec lcq1718 (ec lcq1719 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1721 : lcUBinaryAt 64 8 1 lcStock255 lcPin1 lcPin6 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1720]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1722 : lcUBinaryAt 64 8 1 lcStock255 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1723 : lcUAtom 64 8 1 lcStock255 lcPin1 = false := by
  apply lcUAtomSplit lcq1700
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1710 (ec lcq1711 (ec lcq1721 (ec lcq1722 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1724 : lcUUnaryAt 64 8 1 lcStock255 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1725 : lcUBinaryAt 64 8 1 lcStock255 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1726 : lcUBinaryAt 64 8 1 lcStock255 lcPin2 lcPin6 = false := by decide +kernel

def lcq1727 : List Nat := [(lcPin2 ||| lcPin7), lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1728 : lcUAtom 64 7 1 lcq1727 (lcPin2 ||| lcPin7) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1729 : lcUAtom 64 7 1 lcq1727 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1730 : lcUAtom 64 7 1 lcq1727 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1731 : lcUAtom 64 7 1 lcq1727 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1732 : lcUAtom 64 7 1 lcq1727 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1733 : lcUAtom 64 7 1 lcq1727 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1734 : lcUAtom 64 7 1 lcq1727 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1735 : lcUFast 64 8 1 ((lcPin2 ||| lcPin7) :: ((lcStock255.erase lcPin2).erase lcPin7)) = false := by
  change lcUFast 64 8 1 lcq1727 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1728 (ec lcq1729 (ec lcq1730 (ec lcq1731 (ec lcq1732 (ec lcq1733 (ec lcq1734 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1736 : lcUBinaryAt 64 8 1 lcStock255 lcPin2 lcPin7 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1735]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1737 : lcUAtom 64 8 1 lcStock255 lcPin2 = false := by
  apply lcUAtomSplit lcq1724
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1725 (ec lcq1726 (ec lcq1736 en))))))))


def lcq1738 : List Nat := [(lcPin3 ^^^ lcMask 64), lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1739 : lcUAtom 64 7 0 lcq1738 (lcPin3 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1740 : lcUAtom 64 7 0 lcq1738 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1741 : lcUAtom 64 7 0 lcq1738 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1742 : lcUAtom 64 7 0 lcq1738 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1743 : lcUAtom 64 7 0 lcq1738 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1744 : lcUAtom 64 7 0 lcq1738 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1745 : lcUAtom 64 7 0 lcq1738 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1746 : lcUAtom 64 7 0 lcq1738 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1747 : lcUAtom 64 7 0 lcq1738 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1748 : lcUFast 64 8 0 ((lcPin3 ^^^ lcMask 64) :: lcStock255) = false := by
  change lcUFast 64 8 0 lcq1738 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1739 (ec lcq1740 (ec lcq1741 (ec lcq1742 (ec lcq1743 (ec lcq1744 (ec lcq1745 (ec lcq1746 (ec lcq1747 en)))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1749 : lcUUnaryAt 64 8 1 lcStock255 lcPin3 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq1748]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1750 : lcUAtom 64 8 1 lcStock255 lcPin3 = false := by
  apply lcUAtomSplit lcq1749
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1751 : lcUUnaryAt 64 8 1 lcStock255 lcPin4 = false := by decide +kernel

def lcq1752 : List Nat := [(lcPin4 ||| lcPin2), lcPin0, lcPin1, lcPin3, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1753 : lcUAtom 64 7 1 lcq1752 (lcPin4 ||| lcPin2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1754 : lcUAtom 64 7 1 lcq1752 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1755 : lcUAtom 64 7 1 lcq1752 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1756 : lcUAtom 64 7 1 lcq1752 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1757 : lcUAtom 64 7 1 lcq1752 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1758 : lcUAtom 64 7 1 lcq1752 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1759 : lcUAtom 64 7 1 lcq1752 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1760 : lcUFast 64 8 1 ((lcPin4 ||| lcPin2) :: ((lcStock255.erase lcPin4).erase lcPin2)) = false := by
  change lcUFast 64 8 1 lcq1752 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1753 (ec lcq1754 (ec lcq1755 (ec lcq1756 (ec lcq1757 (ec lcq1758 (ec lcq1759 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1761 : lcUBinaryAt 64 8 1 lcStock255 lcPin4 lcPin2 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1760]
  decide +kernel

def lcq1762 : List Nat := [(lcPin4 &&& lcPin3), lcPin0, lcPin1, lcPin2, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1763 : lcUAtom 64 7 1 lcq1762 (lcPin4 &&& lcPin3) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1764 : lcUAtom 64 7 1 lcq1762 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1765 : lcUAtom 64 7 1 lcq1762 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1766 : lcUAtom 64 7 1 lcq1762 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1767 : lcUAtom 64 7 1 lcq1762 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1768 : lcUAtom 64 7 1 lcq1762 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1769 : lcUAtom 64 7 1 lcq1762 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1770 : lcUFast 64 8 1 ((lcPin4 &&& lcPin3) :: ((lcStock255.erase lcPin4).erase lcPin3)) = false := by
  change lcUFast 64 8 1 lcq1762 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1763 (ec lcq1764 (ec lcq1765 (ec lcq1766 (ec lcq1767 (ec lcq1768 (ec lcq1769 en)))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1771 : lcUFast 64 8 1 ((lcPin4 &&& lcPin3) :: lcPin4 :: ((lcStock255.erase lcPin4).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1772 : lcUFast 64 8 1 ((lcPin4 ||| lcPin3) :: ((lcStock255.erase lcPin4).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1773 : lcUBinaryAt 64 8 1 lcStock255 lcPin4 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1770, lcq1771, lcq1772]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1774 : lcUAtom 64 8 1 lcStock255 lcPin4 = false := by
  apply lcUAtomSplit lcq1751
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1761 (ec lcq1773 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


def lcq1775 : List Nat := [(lcPin5 ^^^ lcMask 64), lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1776 : lcUAtom 64 7 0 lcq1775 (lcPin5 ^^^ lcMask 64) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1777 : lcUAtom 64 7 0 lcq1775 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1778 : lcUAtom 64 7 0 lcq1775 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1779 : lcUAtom 64 7 0 lcq1775 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1780 : lcUAtom 64 7 0 lcq1775 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1781 : lcUAtom 64 7 0 lcq1775 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1782 : lcUAtom 64 7 0 lcq1775 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1783 : lcUAtom 64 7 0 lcq1775 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1784 : lcUAtom 64 7 0 lcq1775 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1785 : lcUFast 64 8 0 ((lcPin5 ^^^ lcMask 64) :: lcStock255) = false := by
  change lcUFast 64 8 0 lcq1775 = false
  apply lcUFront (by decide +kernel)
  exact (ec lcq1776 (ec lcq1777 (ec lcq1778 (ec lcq1779 (ec lcq1780 (ec lcq1781 (ec lcq1782 (ec lcq1783 (ec lcq1784 en)))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1786 : lcUUnaryAt 64 8 1 lcStock255 lcPin5 = false := by
  simp only [lcUUnaryAt, lcFastUn, lcForceEq, lcq1785]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1787 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: ((lcStock255.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1788 : lcUFast 64 8 1 ((lcPin5 ||| lcPin3) :: lcPin3 :: ((lcStock255.erase lcPin5).erase lcPin3)) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1789 : lcUBinaryAt 64 8 1 lcStock255 lcPin5 lcPin3 = false := by
  simp only [lcUBinaryAt, lcFastBin, lcForceEq, lcq1787, lcq1788]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1790 : lcUAtom 64 8 1 lcStock255 lcPin5 = false := by
  apply lcUAtomSplit lcq1786
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1789 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1791 : lcUUnaryAt 64 8 1 lcStock255 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1792 : lcUBinaryAt 64 8 1 lcStock255 lcPin6 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1793 : lcUAtom 64 8 1 lcStock255 lcPin6 = false := by
  apply lcUAtomSplit lcq1791
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1792 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1794 : lcUUnaryAt 64 8 1 lcStock255 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1795 : lcUBinaryAt 64 8 1 lcStock255 lcPin7 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1796 : lcUAtom 64 8 1 lcStock255 lcPin7 = false := by
  apply lcUAtomSplit lcq1794
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1795 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed255n1 : lcUFast 64 9 1 lcStock255 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1699 (ec lcq1723 (ec lcq1737 (ec lcq1750 (ec lcq1774 (ec lcq1790 (ec lcq1793 (ec lcq1796 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1797 : lcUUnaryAt 64 8 2 lcStock255 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1798 : lcUBinaryAt 64 8 2 lcStock255 lcPin0 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1799 : lcUBinaryAt 64 8 2 lcStock255 lcPin0 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1800 : lcUBinaryAt 64 8 2 lcStock255 lcPin0 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1801 : lcUBinaryAt 64 8 2 lcStock255 lcPin0 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1802 : lcUAtom 64 8 2 lcStock255 lcPin0 = false := by
  apply lcUAtomSplit lcq1797
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1798 (ec lcq1799 (ec lcq1800 (ec lcq1801 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1803 : lcUUnaryAt 64 8 2 lcStock255 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1804 : lcUBinaryAt 64 8 2 lcStock255 lcPin1 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1805 : lcUBinaryAt 64 8 2 lcStock255 lcPin1 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1806 : lcUBinaryAt 64 8 2 lcStock255 lcPin1 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1807 : lcUBinaryAt 64 8 2 lcStock255 lcPin1 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1808 : lcUAtom 64 8 2 lcStock255 lcPin1 = false := by
  apply lcUAtomSplit lcq1803
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1804 (ec lcq1805 (ec lcq1806 (ec lcq1807 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1809 : lcUUnaryAt 64 8 2 lcStock255 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1810 : lcUBinaryAt 64 8 2 lcStock255 lcPin2 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1811 : lcUBinaryAt 64 8 2 lcStock255 lcPin2 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1812 : lcUBinaryAt 64 8 2 lcStock255 lcPin2 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1813 : lcUAtom 64 8 2 lcStock255 lcPin2 = false := by
  apply lcUAtomSplit lcq1809
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1810 (ec lcq1811 (ec lcq1812 en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1814 : lcUAtom 64 8 2 lcStock255 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1815 : lcUUnaryAt 64 8 2 lcStock255 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1816 : lcUBinaryAt 64 8 2 lcStock255 lcPin4 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1817 : lcUBinaryAt 64 8 2 lcStock255 lcPin4 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1818 : lcUAtom 64 8 2 lcStock255 lcPin4 = false := by
  apply lcUAtomSplit lcq1815
  exact (ec (by decide +kernel) (ec (by decide +kernel) (ec lcq1816 (ec lcq1817 (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) (ec (by decide +kernel) en))))))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1819 : lcUAtom 64 8 2 lcStock255 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1820 : lcUAtom 64 8 2 lcStock255 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcq1821 : lcUAtom 64 8 2 lcStock255 lcPin7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed255n2 : lcUFast 64 9 2 lcStock255 = false := by
  apply lcUFront (by decide +kernel)
  exact (ec lcq1802 (ec lcq1808 (ec lcq1813 (ec lcq1814 (ec lcq1818 (ec lcq1819 (ec lcq1820 (ec lcq1821 en))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAllClosed : ∀ i ∈ lcHardCases, i.2 ≠ 0 → lcUFast 64 9 i.2 i.1 = false := by
  intro i hi hpos
  simp only [lcHardCases, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcClosed119n1
  · exact lcClosed119n2
  · exact lcClosed119n3
  · exact lcClosed119n4
  · exact lcClosed123n1
  · exact lcClosed123n2
  · exact lcClosed123n3
  · exact lcClosed123n4
  · exact lcClosed125n1
  · exact lcClosed125n2
  · exact lcClosed125n3
  · exact lcClosed125n4
  · exact lcClosed126n1
  · exact lcClosed126n2
  · exact lcClosed126n3
  · exact lcClosed126n4
  · exact lcClosed127n1
  · exact lcClosed127n2
  · exact lcClosed127n3
  · exact lcClosed183n1
  · exact lcClosed183n2
  · exact lcClosed183n3
  · exact lcClosed183n4
  · exact lcClosed187n1
  · exact lcClosed187n2
  · exact lcClosed187n3
  · exact lcClosed187n4
  · exact lcClosed189n1
  · exact lcClosed189n2
  · exact lcClosed189n3
  · exact lcClosed189n4
  · exact lcClosed190n1
  · exact lcClosed190n2
  · exact lcClosed190n3
  · exact lcClosed190n4
  · exact lcClosed191n1
  · exact lcClosed191n2
  · exact lcClosed191n3
  · exact lcClosed215n1
  · exact lcClosed215n2
  · exact lcClosed215n3
  · exact lcClosed215n4
  · exact lcClosed219n1
  · exact lcClosed219n2
  · exact lcClosed219n3
  · exact lcClosed219n4
  · exact lcClosed221n1
  · exact lcClosed221n2
  · exact lcClosed221n3
  · exact lcClosed221n4
  · exact lcClosed222n1
  · exact lcClosed222n2
  · exact lcClosed222n3
  · exact lcClosed222n4
  · exact lcClosed223n1
  · exact lcClosed223n2
  · exact lcClosed223n3
  · exact lcClosed231n1
  · exact lcClosed231n2
  · exact lcClosed231n3
  · exact lcClosed231n4
  · exact lcClosed235n1
  · exact lcClosed235n2
  · exact lcClosed235n3
  · exact lcClosed235n4
  · exact lcClosed237n1
  · exact lcClosed237n2
  · exact lcClosed237n3
  · exact lcClosed237n4
  · exact lcClosed238n1
  · exact lcClosed238n2
  · exact lcClosed238n3
  · exact lcClosed238n4
  · exact lcClosed239n1
  · exact lcClosed239n2
  · exact lcClosed239n3
  · exact lcClosed247n1
  · exact lcClosed247n2
  · exact lcClosed247n3
  · exact lcClosed251n1
  · exact lcClosed251n2
  · exact lcClosed251n3
  · exact lcClosed253n1
  · exact lcClosed253n2
  · exact lcClosed253n3
  · exact lcClosed254n1
  · exact lcClosed254n2
  · exact lcClosed254n3
  · exact (hpos rfl).elim
  · exact lcClosed255n1
  · exact lcClosed255n2

namespace Archive
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)

theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩

theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail

def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs

def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs

theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega

theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩

theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun

end Live

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 128)

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc
def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r)

theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz

theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)

theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        cases gs with
        | nil => simp [optimized, singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩
theorem inputs_nodup : inputs.Nodup := by decide +kernel

def entry0_0 : ℕ × ℕ × List W := (0, 0xffffffffff0707070707070707, [0xffffffffff0707070707070707, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_1 : ℕ × ℕ × List W := (0, 0xffff0000ffffff1919191919191919, [0xffff0000ffffff1919191919191919, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_2 : ℕ × ℕ × List W := (1, 0xff00000000ffffffe1e1e1e1e1e1e1e1, [0xff00000000ffffffe1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_3 : ℕ × ℕ × List W := (0, 0xff00000000ffffffe1e1e1e1e1e1e1e1, [0xff00000000ffffffe1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_4 : ℕ × ℕ × List W := (0, 0xff0000000000000000, [0xff0000000000000000, 0xffffff0101010101010101, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_5 : ℕ × ℕ × List W := (0, 0xff00000000ffffff0b0b0b0b0b0b0b0b, [0xff00000000ffffff0b0b0b0b0b0b0b0b, 0xffffff0101010101010101, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry0_6 : ℕ × ℕ × List W := (0, 0x101010101010101, [0x101010101010101, 0xffffff0101010101010101, 0xff00ff0000002121212121212121, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])

def tab0 : List (ℕ × ℕ × List W) := [entry0_0, entry0_1, entry0_2, entry0_3, entry0_4, entry0_5, entry0_6]

def entry1_0 : ℕ × ℕ × List W := (2, 0xff00ffffffff2121212121212121, [0xff00ffffffff2121212121212121, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])

def tab1 : List (ℕ × ℕ × List W) := [entry1_0]

def entry2_0 : ℕ × ℕ × List W := (1, 0xff00ffffffff2121212121212121, [0xff00ffffffff2121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry2_1 : ℕ × ℕ × List W := (1, 0xff00ffffffff2121212121212121, [0xff00ffffffff2121212121212121, 0xff00ff0000002121212121212121, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry2_2 : ℕ × ℕ × List W := (0, 0xff00ffffffff2121212121212121, [0xff00ffffffff2121212121212121, 0xffffff0101010101010101, 0xff00ff0000002121212121212121, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry2_3 : ℕ × ℕ × List W := (0, 0xff000000000000000000, [0xff000000000000000000, 0xffffff0101010101010101, 0xff00000000ff004444444444444444, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry2_4 : ℕ × ℕ × List W := (0, 0xff000000ffffff4545454545454545, [0xff000000ffffff4545454545454545, 0xffffff0101010101010101, 0xff00000000ff004444444444444444, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])

def tab2 : List (ℕ × ℕ × List W) := [entry2_0, entry2_1, entry2_2, entry2_3, entry2_4]

def entry3_0 : ℕ × ℕ × List W := (0, 0xff00000000000000000000, [0xff00000000000000000000, 0xffffff0101010101010101, 0xff00ff00009090909090909090, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry3_1 : ℕ × ℕ × List W := (0, 0xff00ffffff9191919191919191, [0xff00ffffff9191919191919191, 0xffffff0101010101010101, 0xff00ff00009090909090909090, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry3_2 : ℕ × ℕ × List W := (0, 0xffffffff0000001e1e1e1e1e1e1e1e, [0xffffffff0000001e1e1e1e1e1e1e1e, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xffffff0101010101010101, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_3 : ℕ × ℕ × List W := (0, 0xff0000ffff000000e6e6e6e6e6e6e6e6, [0xff0000ffff000000e6e6e6e6e6e6e6e6, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_4 : ℕ × ℕ × List W := (0, 0x202020202020202, [0x202020202020202, 0xffff0000000606060606060606, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_5 : ℕ × ℕ × List W := (2, 0xff0000ffff0000ff0e0e0e0e0e0e0e0e, [0xff0000ffff0000ff0e0e0e0e0e0e0e0e, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_6 : ℕ × ℕ × List W := (1, 0xff0000ffff0000ff0e0e0e0e0e0e0e0e, [0xff0000ffff0000ff0e0e0e0e0e0e0e0e, 0xffff0000000606060606060606, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_7 : ℕ × ℕ × List W := (1, 0xff0000ffff0000ff0e0e0e0e0e0e0e0e, [0xff0000ffff0000ff0e0e0e0e0e0e0e0e, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_8 : ℕ × ℕ × List W := (0, 0xff0000ffff0000ff0e0e0e0e0e0e0e0e, [0xff0000ffff0000ff0e0e0e0e0e0e0e0e, 0xffff0000000606060606060606, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_9 : ℕ × ℕ × List W := (0, 0xff0000000000000000000000, [0xff0000000000000000000000, 0xffff0000000606060606060606, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_10 : ℕ × ℕ × List W := (0, 0xffffff0000002727272727272727, [0xffffff0000002727272727272727, 0xffff0000000606060606060606, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry3_11 : ℕ × ℕ × List W := (0, 0x404040404040404, [0x404040404040404, 0xffff0000000606060606060606, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])

def tab3 : List (ℕ × ℕ × List W) := [entry3_0, entry3_1, entry3_2, entry3_3, entry3_4, entry3_5, entry3_6, entry3_7, entry3_8, entry3_9, entry3_10, entry3_11]

def entry4_0 : ℕ × ℕ × List W := (2, 0xff00ffff00ff004646464646464646, [0xff00ffff00ff004646464646464646, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry4_1 : ℕ × ℕ × List W := (1, 0xff00ffff00ff004646464646464646, [0xff00ffff00ff004646464646464646, 0xffff0000000606060606060606, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry4_2 : ℕ × ℕ × List W := (1, 0xff00ffff00ff004646464646464646, [0xff00ffff00ff004646464646464646, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry4_3 : ℕ × ℕ × List W := (0, 0xff00ffff00ff004646464646464646, [0xff00ffff00ff004646464646464646, 0xffff0000000606060606060606, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry4_4 : ℕ × ℕ × List W := (0, 0xff000000000000000000000000, [0xff000000000000000000000000, 0xffff0000000606060606060606, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry4_5 : ℕ × ℕ × List W := (0, 0xffffff00009696969696969696, [0xffffff00009696969696969696, 0xffff0000000606060606060606, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry4_6 : ℕ × ℕ × List W := (0, 0xffffff0000000000f8f8f8f8f8f8f8f8, [0xffffff0000000000f8f8f8f8f8f8f8f8, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry4_7 : ℕ × ℕ × List W := (0, 0x808080808080808, [0x808080808080808, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])

def tab4 : List (ℕ × ℕ × List W) := [entry4_0, entry4_1, entry4_2, entry4_3, entry4_4, entry4_5, entry4_6, entry4_7]

def entry5_0 : ℕ × ℕ × List W := (2, 0xffffff00000000ff1a1a1a1a1a1a1a1a, [0xffffff00000000ff1a1a1a1a1a1a1a1a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_1 : ℕ × ℕ × List W := (1, 0xffffff00000000ff1a1a1a1a1a1a1a1a, [0xffffff00000000ff1a1a1a1a1a1a1a1a, 0xffff00000000001818181818181818, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_2 : ℕ × ℕ × List W := (1, 0xffffff00000000ff1a1a1a1a1a1a1a1a, [0xffffff00000000ff1a1a1a1a1a1a1a1a, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_3 : ℕ × ℕ × List W := (0, 0xffffff00000000ff1a1a1a1a1a1a1a1a, [0xffffff00000000ff1a1a1a1a1a1a1a1a, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_4 : ℕ × ℕ × List W := (0, 0xff00000000000000000000000000, [0xff00000000000000000000000000, 0xffff00000000001818181818181818, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_5 : ℕ × ℕ × List W := (0, 0xffff00ff0000003939393939393939, [0xffff00ff0000003939393939393939, 0xffff00000000001818181818181818, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry5_6 : ℕ × ℕ × List W := (0, 0xff0000000000000000000000000000, [0xff0000000000000000000000000000, 0xffff00000000001818181818181818, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry5_7 : ℕ × ℕ × List W := (0, 0xffff000000ff005c5c5c5c5c5c5c5c, [0xffff000000ff005c5c5c5c5c5c5c5c, 0xffff00000000001818181818181818, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry5_8 : ℕ × ℕ × List W := (0, 0x1010101010101010, [0x1010101010101010, 0xffff00000000001818181818181818, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry5_9 : ℕ × ℕ × List W := (2, 0xffffff00ff00009898989898989898, [0xffffff00ff00009898989898989898, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry5_10 : ℕ × ℕ × List W := (1, 0xffffff00ff00009898989898989898, [0xffffff00ff00009898989898989898, 0xffff00000000001818181818181818, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry5_11 : ℕ × ℕ × List W := (1, 0xffffff00ff00009898989898989898, [0xffffff00ff00009898989898989898, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry5_12 : ℕ × ℕ × List W := (0, 0xffffff00ff00009898989898989898, [0xffffff00ff00009898989898989898, 0xffff00000000001818181818181818, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])

def tab5 : List (ℕ × ℕ × List W) := [entry5_0, entry5_1, entry5_2, entry5_3, entry5_4, entry5_5, entry5_6, entry5_7, entry5_8, entry5_9, entry5_10, entry5_11, entry5_12]

def entry6_0 : ℕ × ℕ × List W := (1, 0xff000000000000000000000000000000, [0xff000000000000000000000000000000, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_1 : ℕ × ℕ × List W := (0, 0xff000000000000000000000000000000, [0xff000000000000000000000000000000, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_2 : ℕ × ℕ × List W := (0, 0xff000000000000ffeaeaeaeaeaeaeaea, [0xff000000000000ffeaeaeaeaeaeaeaea, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_3 : ℕ × ℕ × List W := (0, 0x2020202020202020, [0x2020202020202020, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_4 : ℕ × ℕ × List W := (2, 0xff00ff00ff000000e1e1e1e1e1e1e1e1, [0xff00ff00ff000000e1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_5 : ℕ × ℕ × List W := (1, 0xff00ff00ff000000e1e1e1e1e1e1e1e1, [0xff00ff00ff000000e1e1e1e1e1e1e1e1, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_6 : ℕ × ℕ × List W := (1, 0xff00ff00ff000000e1e1e1e1e1e1e1e1, [0xff00ff00ff000000e1e1e1e1e1e1e1e1, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_7 : ℕ × ℕ × List W := (0, 0xff00ff00ff000000e1e1e1e1e1e1e1e1, [0xff00ff00ff000000e1e1e1e1e1e1e1e1, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry6_8 : ℕ × ℕ × List W := (0, 0x4040404040404040, [0x4040404040404040, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry6_9 : ℕ × ℕ × List W := (2, 0xffff00000000ff00e4e4e4e4e4e4e4e4, [0xffff00000000ff00e4e4e4e4e4e4e4e4, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry6_10 : ℕ × ℕ × List W := (1, 0xffff00000000ff00e4e4e4e4e4e4e4e4, [0xffff00000000ff00e4e4e4e4e4e4e4e4, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry6_11 : ℕ × ℕ × List W := (1, 0xffff00000000ff00e4e4e4e4e4e4e4e4, [0xffff00000000ff00e4e4e4e4e4e4e4e4, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry6_12 : ℕ × ℕ × List W := (0, 0xffff00000000ff00e4e4e4e4e4e4e4e4, [0xffff00000000ff00e4e4e4e4e4e4e4e4, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry6_13 : ℕ × ℕ × List W := (0, 0x8080808080808080, [0x8080808080808080, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry6_14 : ℕ × ℕ × List W := (2, 0xff0000ff00ff0000f0f0f0f0f0f0f0f0, [0xff0000ff00ff0000f0f0f0f0f0f0f0f0, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry6_15 : ℕ × ℕ × List W := (1, 0xff0000ff00ff0000f0f0f0f0f0f0f0f0, [0xff0000ff00ff0000f0f0f0f0f0f0f0f0, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])

def tab6 : List (ℕ × ℕ × List W) := [entry6_0, entry6_1, entry6_2, entry6_3, entry6_4, entry6_5, entry6_6, entry6_7, entry6_8, entry6_9, entry6_10, entry6_11, entry6_12, entry6_13, entry6_14, entry6_15]

def entry7_0 : ℕ × ℕ × List W := (1, 0xff0000ff00ff0000f0f0f0f0f0f0f0f0, [0xff0000ff00ff0000f0f0f0f0f0f0f0f0, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry7_1 : ℕ × ℕ × List W := (0, 0xff0000ff00ff0000f0f0f0f0f0f0f0f0, [0xff0000ff00ff0000f0f0f0f0f0f0f0f0, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry7_2 : ℕ × ℕ × List W := (0, 0xff00ff00ff0000ff2b2b2b2b2b2b2b2b, [0xff00ff00ff0000ff2b2b2b2b2b2b2b2b, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090])
def entry7_3 : ℕ × ℕ × List W := (0, 0xffff00000000ffff4e4e4e4e4e4e4e4e, [0xffff00000000ffff4e4e4e4e4e4e4e4e, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090])
def entry7_4 : ℕ × ℕ × List W := (0, 0xff0000ff00ff00ff9a9a9a9a9a9a9a9a, [0xff0000ff00ff00ff9a9a9a9a9a9a9a9a, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444])
def entry7_5 : ℕ × ℕ × List W := (0, 0xffff00ff00ff006565656565656565, [0xffff00ff00ff006565656565656565, 0xff00ff0000002121212121212121, 0xff00000000ff004444444444444444, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff00009090909090909090])
def entry7_6 : ℕ × ℕ × List W := (0, 0xffffffff0000b1b1b1b1b1b1b1b1, [0xffffffff0000b1b1b1b1b1b1b1b1, 0xff00ff0000002121212121212121, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00000000ff004444444444444444])
def entry7_7 : ℕ × ℕ × List W := (0, 0xff00ff00ffff00d4d4d4d4d4d4d4d4, [0xff00ff00ffff00d4d4d4d4d4d4d4d4, 0xff00000000ff004444444444444444, 0xff00ff00009090909090909090, 0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000000000ff0a0a0a0a0a0a0a0a, 0xff00ff0000002121212121212121])

def tab7 : List (ℕ × ℕ × List W) := [entry7_0, entry7_1, entry7_2, entry7_3, entry7_4, entry7_5, entry7_6, entry7_7]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_0 : (!optimized 8 entry0_0.1 entry0_0.2.1 entry0_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_1 : (!optimized 8 entry0_1.1 entry0_1.2.1 entry0_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_2 : (!optimized 8 entry0_2.1 entry0_2.2.1 entry0_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_3 : (!optimized 8 entry0_3.1 entry0_3.2.1 entry0_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_4 : (!optimized 8 entry0_4.1 entry0_4.2.1 entry0_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_5 : (!optimized 8 entry0_5.1 entry0_5.2.1 entry0_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check0_6 : (!optimized 8 entry0_6.1 entry0_6.2.1 entry0_6.2.2) = true := by decide +kernel

theorem leaf0 : tab0.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab0, List.all_cons, List.all_nil, check0_0, check0_1, check0_2, check0_3, check0_4, check0_5, check0_6, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check1_0 : (!optimized 8 entry1_0.1 entry1_0.2.1 entry1_0.2.2) = true := by decide +kernel

theorem leaf1 : tab1.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab1, List.all_cons, List.all_nil, check1_0, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check2_0 : (!optimized 8 entry2_0.1 entry2_0.2.1 entry2_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check2_1 : (!optimized 8 entry2_1.1 entry2_1.2.1 entry2_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check2_2 : (!optimized 8 entry2_2.1 entry2_2.2.1 entry2_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check2_3 : (!optimized 8 entry2_3.1 entry2_3.2.1 entry2_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check2_4 : (!optimized 8 entry2_4.1 entry2_4.2.1 entry2_4.2.2) = true := by decide +kernel

theorem leaf2 : tab2.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab2, List.all_cons, List.all_nil, check2_0, check2_1, check2_2, check2_3, check2_4, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_0 : (!optimized 8 entry3_0.1 entry3_0.2.1 entry3_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_1 : (!optimized 8 entry3_1.1 entry3_1.2.1 entry3_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_2 : (!optimized 8 entry3_2.1 entry3_2.2.1 entry3_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_3 : (!optimized 8 entry3_3.1 entry3_3.2.1 entry3_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_4 : (!optimized 8 entry3_4.1 entry3_4.2.1 entry3_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_5 : (!optimized 8 entry3_5.1 entry3_5.2.1 entry3_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_6 : (!optimized 8 entry3_6.1 entry3_6.2.1 entry3_6.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_7 : (!optimized 8 entry3_7.1 entry3_7.2.1 entry3_7.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_8 : (!optimized 8 entry3_8.1 entry3_8.2.1 entry3_8.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_9 : (!optimized 8 entry3_9.1 entry3_9.2.1 entry3_9.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_10 : (!optimized 8 entry3_10.1 entry3_10.2.1 entry3_10.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check3_11 : (!optimized 8 entry3_11.1 entry3_11.2.1 entry3_11.2.2) = true := by decide +kernel

theorem leaf3 : tab3.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab3, List.all_cons, List.all_nil, check3_0, check3_1, check3_2, check3_3, check3_4, check3_5, check3_6, check3_7, check3_8, check3_9, check3_10, check3_11, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_0 : (!optimized 8 entry4_0.1 entry4_0.2.1 entry4_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_1 : (!optimized 8 entry4_1.1 entry4_1.2.1 entry4_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_2 : (!optimized 8 entry4_2.1 entry4_2.2.1 entry4_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_3 : (!optimized 8 entry4_3.1 entry4_3.2.1 entry4_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_4 : (!optimized 8 entry4_4.1 entry4_4.2.1 entry4_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_5 : (!optimized 8 entry4_5.1 entry4_5.2.1 entry4_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_6 : (!optimized 8 entry4_6.1 entry4_6.2.1 entry4_6.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check4_7 : (!optimized 8 entry4_7.1 entry4_7.2.1 entry4_7.2.2) = true := by decide +kernel

theorem leaf4 : tab4.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab4, List.all_cons, List.all_nil, check4_0, check4_1, check4_2, check4_3, check4_4, check4_5, check4_6, check4_7, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_0 : (!optimized 8 entry5_0.1 entry5_0.2.1 entry5_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_1 : (!optimized 8 entry5_1.1 entry5_1.2.1 entry5_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_2 : (!optimized 8 entry5_2.1 entry5_2.2.1 entry5_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_3 : (!optimized 8 entry5_3.1 entry5_3.2.1 entry5_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_4 : (!optimized 8 entry5_4.1 entry5_4.2.1 entry5_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_5 : (!optimized 8 entry5_5.1 entry5_5.2.1 entry5_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_6 : (!optimized 8 entry5_6.1 entry5_6.2.1 entry5_6.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_7 : (!optimized 8 entry5_7.1 entry5_7.2.1 entry5_7.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_8 : (!optimized 8 entry5_8.1 entry5_8.2.1 entry5_8.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_9 : (!optimized 8 entry5_9.1 entry5_9.2.1 entry5_9.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_10 : (!optimized 8 entry5_10.1 entry5_10.2.1 entry5_10.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_11 : (!optimized 8 entry5_11.1 entry5_11.2.1 entry5_11.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check5_12 : (!optimized 8 entry5_12.1 entry5_12.2.1 entry5_12.2.2) = true := by decide +kernel

theorem leaf5 : tab5.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab5, List.all_cons, List.all_nil, check5_0, check5_1, check5_2, check5_3, check5_4, check5_5, check5_6, check5_7, check5_8, check5_9, check5_10, check5_11, check5_12, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_0 : (!optimized 8 entry6_0.1 entry6_0.2.1 entry6_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_1 : (!optimized 8 entry6_1.1 entry6_1.2.1 entry6_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_2 : (!optimized 8 entry6_2.1 entry6_2.2.1 entry6_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_3 : (!optimized 8 entry6_3.1 entry6_3.2.1 entry6_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_4 : (!optimized 8 entry6_4.1 entry6_4.2.1 entry6_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_5 : (!optimized 8 entry6_5.1 entry6_5.2.1 entry6_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_6 : (!optimized 8 entry6_6.1 entry6_6.2.1 entry6_6.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_7 : (!optimized 8 entry6_7.1 entry6_7.2.1 entry6_7.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_8 : (!optimized 8 entry6_8.1 entry6_8.2.1 entry6_8.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_9 : (!optimized 8 entry6_9.1 entry6_9.2.1 entry6_9.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_10 : (!optimized 8 entry6_10.1 entry6_10.2.1 entry6_10.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_11 : (!optimized 8 entry6_11.1 entry6_11.2.1 entry6_11.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_12 : (!optimized 8 entry6_12.1 entry6_12.2.1 entry6_12.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_13 : (!optimized 8 entry6_13.1 entry6_13.2.1 entry6_13.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_14 : (!optimized 8 entry6_14.1 entry6_14.2.1 entry6_14.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check6_15 : (!optimized 8 entry6_15.1 entry6_15.2.1 entry6_15.2.2) = true := by decide +kernel

theorem leaf6 : tab6.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab6, List.all_cons, List.all_nil, check6_0, check6_1, check6_2, check6_3, check6_4, check6_5, check6_6, check6_7, check6_8, check6_9, check6_10, check6_11, check6_12, check6_13, check6_14, check6_15, Bool.and_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_0 : (!optimized 8 entry7_0.1 entry7_0.2.1 entry7_0.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_1 : (!optimized 8 entry7_1.1 entry7_1.2.1 entry7_1.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_2 : (!optimized 8 entry7_2.1 entry7_2.2.1 entry7_2.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_3 : (!optimized 8 entry7_3.1 entry7_3.2.1 entry7_3.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_4 : (!optimized 8 entry7_4.1 entry7_4.2.1 entry7_4.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_5 : (!optimized 8 entry7_5.1 entry7_5.2.1 entry7_5.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_6 : (!optimized 8 entry7_6.1 entry7_6.2.1 entry7_6.2.2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem check7_7 : (!optimized 8 entry7_7.1 entry7_7.2.1 entry7_7.2.2) = true := by decide +kernel

theorem leaf7 : tab7.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [tab7, List.all_cons, List.all_nil, check7_0, check7_1, check7_2, check7_3, check7_4, check7_5, check7_6, check7_7, Bool.and_self]

theorem leaf_all : table.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, Bool.and_self]

def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 8 e last ws

theorem optT_eq : optT = optimized 8 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 8 e last ws <;> simp
  · rfl

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r)

theorem optRoot_eq : optRoot = optimized 9 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != -1) || !(optRoot (10 - l.length) 0 l)) = true := by
  decide +kernel

theorem excludeBuild {k : Nat} (hs : k ≤ 9)
    (h : build basicOps goal k inputs.toFinset) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat h
  have hlenk : gs.length ≤ 9 := Nat.le_trans hlen hs
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 9 l (10 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

end Archive

private def monoDecode (w : Archive.W) : Nat := (w.rotateLeft 64).toNat

private theorem monoRotInv (w : Archive.W) : (w.rotateLeft 64).rotateLeft 64 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have h' : ¬ 64+i < 64 := by omega
    simp [h, h', hi]
  · have h' : i-64 < 64 := by omega
    have hh : 64+(i-64) = i := by omega
    simp [h, h', hh, hi]

private theorem monoRotateAnd (a b : Archive.W) :
    (a &&& b).rotateLeft 64 = a.rotateLeft 64 &&& b.rotateLeft 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64 <;> simp [h, hi]

private theorem monoRotateOr (a b : Archive.W) :
    (a ||| b).rotateLeft 64 = a.rotateLeft 64 ||| b.rotateLeft 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64 <;> simp [h, hi]

private theorem monoDecodeInj : Function.Injective monoDecode := by
  intro a b h
  have eq : a.rotateLeft 64 = b.rotateLeft 64 := BitVec.eq_of_toNat_eq h
  simpa only [monoRotInv] using congrArg (fun w : Archive.W => w.rotateLeft 64) eq

private def monoBitOp (d : Bool) (a b : Archive.W) : Archive.W :=
  if d then a ||| b else a &&& b

private theorem monoDecodeOp (d : Bool) (a b : Archive.W) :
    monoDecode (monoBitOp d a b) = binWord d (monoDecode a) (monoDecode b) := by
  cases d <;> simp [monoDecode, monoBitOp, binWord, monoRotateAnd, monoRotateOr]

private theorem monoBuild {k : Nat} {S : Finset Nat} {av : Finset Archive.W}
    (live : LiveWord (lcMask 64) (lcGoal 64) k 0 S)
    (includeS : ∀ w ∈ S, ∃ v ∈ av, monoDecode v = w) :
    Archive.build Archive.basicOps Archive.goal k av := by
  induction k generalizing S av with
  | zero =>
    obtain ⟨_, hs, _⟩ := live
    obtain ⟨v, hv, dec⟩ := includeS (lcGoal 64) (by simp [hs])
    have closed : monoDecode Archive.goal = lcGoal 64 := by decide +kernel
    have eq := monoDecodeInj (dec.trans closed.symm)
    exact eq ▸ hv
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U,a,b,d,hs,_,_,ab,_,tail⟩
    · omega
    · obtain ⟨x,hx,dx⟩ := includeS a (by simp [hs])
      obtain ⟨y,hy,dy⟩ := includeS b (by simp [hs])
      have xy : x ≠ y := fun e => ab (dx.symm.trans ((congrArg monoDecode e).trans dy))
      let z := monoBitOp d x y
      have dz : monoDecode z = binWord d a b := (monoDecodeOp d x y).trans (by rw [dx,dy])
      have nz := liveWordProper tail _ (Finset.mem_insert_self ..)
      have nz0 : z ≠ 0 := by
        intro e
        apply nz.1
        rw [← dz, e]
        decide +kernel
      have nz1 : z ≠ BitVec.allOnes 128 := by
        intro e
        apply nz.2
        rw [← dz, e]
        decide +kernel
      have belongs : z ∈ Archive.basicOps x y := by
        have hor : z = x &&& y ∨ z = x ||| y := by cases d <;> simp [z,monoBitOp]
        apply List.mem_toFinset.mpr
        change z ∈ ([x &&& y, x ||| y].filter (fun v => v != 0 && v != BitVec.allOnes 128))
        apply List.mem_filter.mpr
        exact ⟨by simpa using hor, by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨nz0,nz1⟩⟩
      refine Or.inr ⟨x,hx,y,hy,xy,z,belongs,ih tail ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with e | keep
      · exact ⟨z,Finset.mem_insert_self ..,dz.trans e.symm⟩
      · obtain ⟨v,hv,eq⟩ := includeS w (by simp [hs,keep])
        exact ⟨v,Finset.mem_insert_of_mem hv,eq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcMonoImpossible {k : Nat} {S : Finset Nat}
    (live : LiveWord (lcMask 64) (lcGoal 64) k 0 S)
    (pins : ∀ w ∈ S, w ∈ lcPins) (cap : k ≤ 9) : False := by
  apply Archive.excludeBuild cap (monoBuild live ?_)
  intro w hw
  have eq : Archive.inputs.map monoDecode = lcPins := by decide +kernel
  have mem := pins w hw
  rw [← eq, List.mem_map] at mem
  obtain ⟨v, hv, same⟩ := mem
  exact ⟨v,List.mem_toFinset.mpr hv,same⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noZeroLive {k : Nat} {ws : List Nat}
    (live : LiveWord (lcMask 64) (lcGoal 64) k 0 ws.toFinset)
    (sub : ws.Sublist lcPins) (cap : k ≤ 9) : False :=
  lcMonoImpossible live (fun _ hw => sub.subset (List.mem_toFinset.mp hw)) cap

end PEqualNP.Outside.L_meta_60947

theorem PEqualNP.Outside.L_meta_60947 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (5805 : ℕ).testBit (4 * u.val + v.val)) C)) := by
  exact PEqualNP.Outside.L_meta_60947.fromRootCases PEqualNP.Outside.L_meta_60947.noZeroLive PEqualNP.Outside.L_meta_60947.lcAllClosed
