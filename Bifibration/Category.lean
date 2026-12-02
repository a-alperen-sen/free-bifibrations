/-
  Minimal category and functor definitions.
  Note: `comp f g` means "first f, then g".
-/

namespace Bif

class Category (Obj : Type) where
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  id_comp : {A B : Obj} → (f : Hom A B) → comp (id A) f = f
  comp_id : {A B : Obj} → (f : Hom A B) → comp f (id B) = f
  comp_assoc : {A B C D : Obj} → (f : Hom A B) → (g : Hom B C) → (h : Hom C D) →
    comp (comp f g) h = comp f (comp g h)

structure CatFunctor (Obj₁ : Type) [Category Obj₁] (Obj₂ : Type) [Category Obj₂] where
  obj : Obj₁ → Obj₂
  map : {A B : Obj₁} → Category.Hom A B → Category.Hom (obj A) (obj B)
  map_id : {A : Obj₁} → map (Category.id A) = Category.id (obj A)
  map_comp : {A B C : Obj₁} → (f : Category.Hom A B) → (g : Category.Hom B C) →
    map (Category.comp f g) = Category.comp (map f) (map g)

end Bif
