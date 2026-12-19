module

public import NonEmpty.ListCorrectByConstruction.Basic
public import Std.Data.HashSet.Basic

@[expose] public section

namespace NonEmpty.HashSetCorrectByConstruction

open NonEmpty.ListCorrectByConstruction

structure NonEmptyHashSet (α : Type u) [BEq α] [Hashable α] where
  head : α
  tail : Std.HashSet α

namespace NonEmptyHashSet

@[inline] def toHashSet {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : Std.HashSet α :=
  s.tail.insert s.head

@[inline] def singleton {α : Type u} [BEq α] [Hashable α]
    (a : α) : NonEmptyHashSet α :=
  ⟨a, ∅⟩

@[inline] def insert {α : Type u} [BEq α] [Hashable α]
    (s : NonEmptyHashSet α) (a : α) : NonEmptyHashSet α :=
  if s.head == a then s else ⟨s.head, s.tail.insert a⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] :
    Singleton α (NonEmptyHashSet α) := ⟨singleton⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] :
    Insert α (NonEmptyHashSet α) := ⟨fun a s => s.insert a⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] [Inhabited α] :
    Inhabited (NonEmptyHashSet α) := ⟨singleton default⟩

@[inline] def containsThenInsert {α : Type u} [BEq α] [Hashable α]
    (s : NonEmptyHashSet α) (a : α) : Bool × NonEmptyHashSet α :=
  if s.head == a then
    (true, s)
  else
    let res := s.tail.containsThenInsert a
    (res.1, ⟨s.head, res.2⟩)

/-- Helper that converts a `Std.HashSet` to `Option (NonEmptyHashSet α)` by taking the first element
encountered during iteration as `head`. -/
@[inline] def ofHashSet? {α : Type u} [BEq α] [Hashable α]
    (s : Std.HashSet α) : Option (NonEmptyHashSet α) :=
  let first? : Option α := Id.run (s.forIn (m := Id) (fun x _ => pure (.done (some x))) none)
  match first? with
  | none => none
  | some h => some ⟨h, s.erase h⟩

/-- Uses `Std.HashSet.ofList` (`HashMap.unitOfList`). Note that if `xs` contains duplicates wrt `==`,
`xs.head` is kept as `head`, and `ofList` keeps the last occurrence among `xs.tail`. -/
@[inline] def ofNonEmptyList {α : Type u} [BEq α] [Hashable α]
    (xs : NonEmptyList α) : NonEmptyHashSet α :=
  ⟨xs.head, Std.HashSet.ofList xs.tail⟩

@[inline] def ofList? {α : Type u} [BEq α] [Hashable α]
    (xs : List α) : Option (NonEmptyHashSet α) :=
  match xs with
  | [] => none
  | x :: tail => some ⟨x, Std.HashSet.ofList tail⟩

@[inline] def ofArray? {α : Type u} [BEq α] [Hashable α]
    (xs : Array α) : Option (NonEmptyHashSet α) :=
  if h : 0 < xs.size then
    let init : NonEmptyHashSet α := ⟨xs[0], Std.HashSet.emptyWithCapacity xs.size⟩
    some (xs.foldl (fun acc x => acc.insert x) init (start := 1))
  else
    none

@[inline] def contains {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) : Bool :=
  s.head == a || s.tail.contains a

@[inline] instance {α : Type u} [BEq α] [Hashable α] : Membership α (NonEmptyHashSet α) where
  mem s a := (s.head == a) = true ∨ a ∈ s.tail

@[inline] instance {α : Type u} [BEq α] [Hashable α] {s : NonEmptyHashSet α} {a : α} :
    Decidable (a ∈ s) :=
  inferInstanceAs (Decidable ((s.head == a) = true ∨ a ∈ s.tail))

@[inline] def erase? {α : Type u} [BEq α] [Hashable α]
    (s : NonEmptyHashSet α) (a : α) : Option (NonEmptyHashSet α) :=
  let tail' := s.tail.erase a
  if s.head == a then
    ofHashSet? tail'
  else
    some ⟨s.head, tail'⟩

@[inline] def size {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : Nat :=
  if s.tail.contains s.head then s.tail.size else s.tail.size + 1

@[inline] def get? {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) : Option α :=
  if s.head == a then some s.head else s.tail.get? a

@[inline] def get {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) (h : a ∈ s) : α :=
  if hhead : s.head == a then
    s.head
  else
    s.tail.get a (by
      rcases h with h1 | h2
      · exact absurd h1 hhead
      · exact h2)

@[inline] def getD {α : Type u} [BEq α] [Hashable α]
    (s : NonEmptyHashSet α) (a : α) (fallback : α) : α :=
  if s.head == a then s.head else s.tail.getD a fallback

@[inline] def get! {α : Type u} [BEq α] [Hashable α] [Inhabited α]
    (s : NonEmptyHashSet α) (a : α) : α :=
  if s.head == a then s.head else s.tail.get! a

@[inline] def foldM {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] {β : Type v}
    (f : β → α → m β) (init : β) (s : NonEmptyHashSet α) : m β := do
  let acc ← f init s.head
  if s.tail.contains s.head then
    s.tail.foldM (fun b x => if s.head == x then pure b else f b x) acc
  else
    s.tail.foldM f acc

@[inline] def fold {α : Type u} [BEq α] [Hashable α] {β : Type v}
    (f : β → α → β) (init : β) (s : NonEmptyHashSet α) : β :=
  let acc := f init s.head
  if s.tail.contains s.head then
    s.tail.fold (fun b x => if s.head == x then b else f b x) acc
  else
    s.tail.fold f acc

@[inline] def forM {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m]
    (f : α → m PUnit) (s : NonEmptyHashSet α) : m PUnit := do
  f s.head
  if s.tail.contains s.head then
    s.tail.forM (fun x => if s.head == x then pure ⟨⟩ else f x)
  else
    s.tail.forM f

@[inline] def forIn {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] {β : Type v}
    (f : α → β → m (ForInStep β)) (init : β) (s : NonEmptyHashSet α) : m β := do
  match ← f s.head init with
  | .done b => return b
  | .yield b =>
    if s.tail.contains s.head then
      s.tail.forIn (fun x acc => if s.head == x then pure (.yield acc) else f x acc) b
    else
      s.tail.forIn f b

instance {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] :
    ForM m (NonEmptyHashSet α) α where
  forM s f := s.forM f

instance {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] :
    ForIn m (NonEmptyHashSet α) α where
  forIn s init f := s.forIn f init

@[inline] def toList {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : List α :=
  if s.tail.contains s.head then
    s.head :: s.tail.toList.filter (fun x => !(s.head == x))
  else
    s.head :: s.tail.toList

@[inline] def toArray {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : Array α :=
  s.fold (fun acc x => acc.push x) (Array.emptyWithCapacity s.size)

@[inline] def filter? {α : Type u} [BEq α] [Hashable α]
    (f : α → Bool) (s : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let tail' := s.tail.filter f
  if f s.head then
    some ⟨s.head, tail'⟩
  else
    ofHashSet? tail'

@[inline] def all {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (p : α → Bool) : Bool :=
  p s.head &&
    if s.tail.contains s.head then
      s.tail.all (fun x => s.head == x || p x)
    else
      s.tail.all p

@[inline] def any {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (p : α → Bool) : Bool :=
  p s.head ||
    if s.tail.contains s.head then
      s.tail.any (fun x => !(s.head == x) && p x)
    else
      s.tail.any p

@[inline] def union {α : Type u} [BEq α] [Hashable α]
    (a b : NonEmptyHashSet α) : NonEmptyHashSet α :=
  let u := a.tail ∪ b.tail
  ⟨a.head, if a.head == b.head then u else u.insert b.head⟩

instance {α : Type u} [BEq α] [Hashable α] :
    Union (NonEmptyHashSet α) := ⟨union⟩

@[inline] def inter? {α : Type u} [BEq α] [Hashable α]
    (a b : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let base := a.tail ∩ b.tail
  let base := if b.contains a.head then base.insert a.head else base
  let base := if a.contains b.head then base.insert b.head else base
  ofHashSet? base

@[inline] def diff? {α : Type u} [BEq α] [Hashable α]
    (a b : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let tailDiff := (a.tail \ b.tail).erase b.head
  if b.contains a.head then
    ofHashSet? tailDiff
  else
    some ⟨a.head, tailDiff⟩

/-- Checks sizes and verifies every element of `a` is contained in `b`. -/
@[inline] instance {α : Type u} [BEq α] [Hashable α] : BEq (NonEmptyHashSet α) where
  beq a b := a.size == b.size && a.all (b.contains ·)

/-- Order-independent hash using XOR over element hashes. -/
@[inline] instance {α : Type u} [BEq α] [Hashable α] : Hashable (NonEmptyHashSet α) where
  hash s := s.fold (init := 0) (fun acc x => acc ^^^ hash x)

instance {α : Type u} [BEq α] [Hashable α] [Repr α] : Repr (NonEmptyHashSet α) where
  reprPrec s prec := reprPrec s.toHashSet prec

end NonEmptyHashSet

end NonEmpty.HashSetCorrectByConstruction
