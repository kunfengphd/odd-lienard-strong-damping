import T4ZZZMesh
namespace T4.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def fits (w i : Nat) : Bool :=
  decide (0 < i ∧ i < nodes (right w)) &&
    (tag w == 2 || i+1 == nodes (right w))

def chk : Nat → Nat → Nat → Bool
  | 0,_,q => q == 0
  | n+1,p,q => fits p (q%512) && chk n (p >>> 193) (q >>> 9)
def stopOK : Tree → Tree → Bool
  | .leaf n p,.leaf k q => (n == k) && chk n p q
  | .join a l r,.join b u v => (a == b) && stopOK l u && stopOK r v
  | _,_ => false

/-- Pair a suffix of an R1 leaf with the nine-bit stop at the very
same position in the second tree. -/
inductive Pair : Tree → Tree → Nat → Nat → Prop where
  | here {i n p q} (hi : i < n) :
       Pair (.leaf n p) (.leaf n q) (p >>> (193*i)) ((q >>> (9*i))%512)
  | left {a l r u v w j} (h : Pair l u w j) :
       Pair (.join a l r) (.join a u v) w j
  | right {a l r u v w j} (h : Pair r v w j) :
       Pair (.join a l r) (.join a u v) w j

theorem chk_spec {n p q i : Nat} (h : chk n p q = true) (hi : i < n) :
    fits (p >>> (193*i)) ((q >>> (9*i))%512) = true := by
  induction n generalizing i p q with
  | zero => omega
  | succ n ih =>
    simp only [chk,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have a := ih h.2 (show i < n by omega)
      simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← Nat.pow_add] at a ⊢
      rwa [show 193*(i+1)=193+193*i by omega,show 9*(i+1)=9+9*i by omega]

theorem stop_spec {tr ct w} (mem : Stored tr w) (ok : stopOK tr ct = true) :
    ∃ j, Pair tr ct w j ∧ fits w j = true := by
  induction mem generalizing ct with
  | @here i n p hi =>
    cases ct with
    | join => simp [stopOK] at ok
    | leaf k q =>
      simp only [stopOK,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,h⟩ := ok
      exact ⟨_,.here hi,chk_spec h hi⟩
  | first _ ih =>
    cases ct with
    | leaf => simp [stopOK] at ok
    | join =>
      simp only [stopOK,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨rfl,h⟩,_⟩ := ok
      obtain ⟨j,p,v⟩ := ih h
      exact ⟨j,.left p,v⟩
  | last _ ih =>
    cases ct with
    | leaf => simp [stopOK] at ok
    | join =>
      simp only [stopOK,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨rfl,_⟩,h⟩ := ok
      obtain ⟨j,p,v⟩ := ih h
      exact ⟨j,.right p,v⟩

-- generated data
def cut0 : Tree := (.join 86016
(.join 40960
(.leaf 21 0x5a2a93c92431e8dc642c1388430160a8501e0e32180b858)
(.leaf 22 0x166af55a99449e4d259228d44a15027e3d1d8e66f3619cc65f))
(.join 124928
(.leaf 21 0x104813fdfaff7d3d5e2ec74391bedb6b3499ac962b0178b8)
(.leaf 22 0x25d2d964ae5b2a93c9647218f47235188ac4e230f86c2a1106)))
theorem cert0 : stopOK data0 cut0 = true := by decide +kernel
def cut1 : Tree := (.join 88064
(.join 43008
(.leaf 22 0xb2552812c8c401d8d4602b1307830160a8501e0e32180b858)
(.leaf 22 0x16ab156aa148a04da5d268f45a1d047e3d1d8e46e35198c45e))
(.join 133120
(.leaf 22 0x22b118642208ff7dbd9e4ee74b95c2dc6c3519ecb63b097cb9)
(.leaf 23 0x53e9b4ba4d1e8942a04fa793a9bcd6673197cb2552b93c8a3d19)))
theorem cert1 : stopOK data1 cut1 = true := by decide +kernel
def cut2 : Tree := (.join 94208
(.join 45056
(.leaf 23 0x16cae5226920863e1c8d05e2a1307030160a8501e0e32180b858)
(.leaf 24 0x602f16eb357aad4ca24f2652a9146a250a803e1e0e870361a0c85f))
(.join 141312
(.leaf 23 0x492411b8bc4e1d0a83405faf97a3c1d8e771b7db4d668b3592c4)
(.leaf 24 0xb7db6d769b3592c560af572b557ac5529f4ba3d0a7d399acc65b28)))
theorem cert2 : stopOK data2 cut2 = true := by decide +kernel
def cut3 : Tree := (.join 98304
(.join 47104
(.leaf 24 0x2e964aa502591c843d1c0cc5c2a1206c30160a8501e0e32180b858)
(.leaf 25 0xc761af974b6592b552a550271309447a2d0e833f9ecec72371a8cc62))
(.join 149504
(.leaf 25 0x13397cae4d228f4662b118642208ff7dbdde4ee75395c2dd6c351a0cb)
(.leaf 25 0x18fc6e2f1386c2617037cbc5d2df6bb3d8abd5aaad469b49a25027937)))
theorem cert3 : stopOK data3 cut3 = true := by decide +kernel
def cut4 : Tree := (.join 104448
(.join 51200
(.leaf 26 0xc8602e15ca64f25114823c1b8c85c291106c30160a0501c0e32180b858)
(.leaf 26 0x1a6ce6531982bd5cad160ac5428d3e9b4b2491c8a43204fa793a9c4da69))
(.join 157696
(.leaf 26 0x2873e9d4da632d94c96411c8c44e1f0b83409fcf97abc5dae872381b6d7)
(.leaf 26 0x347a2d168b439ccc6531f8bc3e0efd7abb5cadb69b2d82b958aa53e9747)))
theorem cert4 : stopOK data4 cut4 = true := by decide +kernel
def cut5 : Tree := (.join 129024
(.join 63488
(.leaf 32 0x3e9e0e870361a0c8602d95ca64e25114803c1b8c85c291086c30160a0501c0e32180b858)
(.leaf 32 0x82c05faf87a3c1d6e771b79b4d66933592c5602f170b357aad4ea24f2692c9146a250a81))
(.join 194560
(.leaf 32 0xc762b0d81bede6eb70b65a2c95fadd5ea54ea551a833d9ccd2612c9448e3f1b8b44a1d0a)
(.leaf 32 0xd1e8f45a2d168b45a3d1e8f45a2d168b45a4d1e8f47a2d168b45a1d0e8743a0cfe6f2f92)))
theorem cert5 : stopOK data5 cut5 = true := by decide +kernel
def cut6 : Tree := (.join 153600
(.join 75776
(.join 36864
(.leaf 19 0x10c7c3a1a8c458250e86c30160a0501c0e32180b858)
(.leaf 19 0x24d1e8a43208fc7a3a9c4da6932984ba582a1409647))
(.join 114688
(.leaf 19 0x391bedb6bb4d9cca633097ab95aac158a85227d3697)
(.leaf 19 0x4d6632c94492411b8bc4e1f0a83409faf97abc5d8e8)))
(.join 231424
(.join 192512
(.leaf 19 0x61b057dbcdd6e36cb4592c15babd4e9f4aa350a7d39)
(.leaf 19 0x67f3f9fcf67b3d9ecf6773b9dcee73399bcbe4b1d8a))
(.join 270336
(.leaf 19 0x68f47a2d168b45a2d0e8743a1d0e8341a0d06833f9f)
(.leaf 19 0x68f47a3d1e8f47a2d268f47a3d1e8f45a2d268f47a3))))
theorem cert6 : stopOK data6 cut6 = true := by decide +kernel
def cut7 : Tree := (.join 178176
(.join 88064
(.join 43008
(.leaf 22 0x9c4a231047a391a0c052220e86830160a04c1c0e32180b858)
(.leaf 22 0x154a651275329548a351084401f0f074379acce632f96cae52))
(.join 133120
(.leaf 22 0x211037fbedeef2773a9cce16eb65a8d06632186bf5dadd64ae)
(.leaf 22 0x2cb61aed62a950a651e873f9dcda652e95496431d8cc52210c)))
(.join 268288
(.join 223232
(.leaf 22 0x3379bcd66b359acd6673399cc6531f8bc3e0efd7abb5cadd69)
(.leaf 22 0x33f9fcfe7f3f9ecf67b3d9ecee773b9dcee73399cce673379b))
(.join 313344
(.leaf 22 0x347a3d1e8b45a2d168b45a1d0e8743a1d0e8341a0d0683419f)
(.leaf 22 0x349a4d269349a3d1e9349a4d269347a3d1e9349a4d268f47a3))))
theorem cert7 : stopOK data7 cut7 = true := by decide +kernel
def cut8 : Tree := (.join 202752
(.join 100352
(.join 49152
(.leaf 25 0x5a2a9449a492290078381a0b84c200e86830160a04c1c0e32180b858)
(.leaf 25 0xc25eae56ab156aa148a04e261268f45a1d067f3d9d8e46e35198c45e))
(.join 151552
(.leaf 25 0x12c93c8e3f1b8b44a1d0a82c05faf97abc1d8e87237db6d769b3994c6)
(.leaf 25 0x195c8e371384c05f2f174b7daecf63af56aad52a75268b419ece26930)))
(.join 305152
(.join 253952
(.leaf 25 0x19bcde6f379acd66b359acce673399cce633198cc6632f97cbe5f2f96)
(.leaf 25 0x1a0cfe7f3f9fcfe7f3d9ecf67b3d9ecee773b9dcee73399cce673399b))
(.join 356352
(.leaf 25 0x1a3d1e8f47a3d1e8b45a2d168b45a2d0e8743a1d0e8743a0d068341a0)
(.leaf 25 0x1a5d2e974ba4d26934ba5d2e9349a4d26934ba5d269349a4d269349a3))))
theorem cert8 : stopOK data8 cut8 = true := by decide +kernel
def cut9 : Tree := (.join 227328
(.join 112640
(.join 55296
(.leaf 28 0x32984ba592a9449848221007837190ac48200e86830160a04c1c0e32180b858)
(.leaf 28 0x6d355a2cd64b1180bc5c2d15eab53a8d3e9b4b2491c8a43208fc7a3a9c4da69))
(.join 169984
(.leaf 28 0xa85328f439fcee6d32974aa4d218ec662b108642209007dbdde6ef75399c4de)
(.leaf 28 0xcb65b2d96cb65b2b95cae572b94c9e3f1787c15faf576b8db6d365b0d72b154)))
(.join 342016
(.join 284672
(.leaf 28 0xce66f379bcde6f359acd66b359acce673399cce673198cc6633197cbe5f2f97)
(.leaf 28 0xd0683419fcfe7f3f9fcfe7f3d9ecf67b3d9ecee773b9dcee77399cce673399c))
(.join 399360
(.leaf 28 0xd269349a3d1e8f47a3d1e8f45a2d168b45a2d168b43a1d0e8743a1d0e8341a0)
(.leaf 28 0xd36974ba5d2e974ba6d2e974ba5d2e974ba5d2e974ba5d2e974ba4d269349a4))))
theorem cert9 : stopOK data9 cut9 = true := by decide +kernel
def cut10 : Tree := (.join 251904
(.join 124928
(.join 61440
(.leaf 31 0x1c4da6932180b8582a1409848220fc7636180a444200e86830160a04c1c0e32180b858)
(.leaf 31 0x3c9dae972b85bad86a34198c861afd76b759ab954a651279349648a351285409f4f275))
(.join 188416
(.leaf 31 0x5d2e16cb3d8ebf5babd4a9d4aa350a7b399acc6592892482391789c3e1707813f9f4f6)
(.leaf 31 0x65f2f96cb65b2d96cb6572b95cae572994ca6532994c9e4f2793c9e471b89c2e06f978)))
(.join 378880
(.join 315392
(.leaf 31 0x673399ccde6f379bcde6f359acd66b359acce673399cce673398cc6633198cbe5f2f97)
(.leaf 31 0x68341a0d0683419fcfe7f3f9fcfe7f3f9ecf67b3d9ecf67b3b9dcee773b9dce673399c))
(.join 442368
(.leaf 31 0x69349a4d269349a4d1e8f47a3d1e8f47a3d168b45a2d168b45a2d0e8743a1d0e8743a0)
(.leaf 31 0x69b4da6d369b4da6d369b4da6d369b4da5d369b4da6d36974ba5d2e974ba5d2e9749a4))))
theorem cert10 : stopOK data10 cut10 = true := by decide +kernel
def cut11 : Tree := (.join 276480
(.join 137216
(.join 67584
(.join 32768
(.leaf 17 0x341709c44200e86830160a04c1c0e32180b858)
(.leaf 17 0x7c3c1d0e06c34190c05c2c150a04c2390c7e3a))
(.join 102400
(.leaf 17 0xc25f2e96cb2572a94aa14ea652a9146a250a80)
(.leaf 17 0x10a82c05faf97abc1d8e872381b6d769b3d96c7)))
(.join 206848
(.join 172032
(.leaf 17 0x151a6d2689409e4e2692f95c9e471f8d45a250e)
(.leaf 17 0x191c8e431987c1dfef777b95bad566b157ab355))
(.join 241664
(.leaf 17 0x194ca6532994c9e4f2793c9e4b2592c964b2591)
(.leaf 17 0x197cbe5f2f96cb65b2d96cb6572b95cae572b94))))
(.join 415744
(.join 346112
(.join 311296
(.leaf 17 0x19acd6673399cce673399cc6633198cc6632f97)
(.leaf 17 0x19cce673399cce66f379bcde6f379acd66b359a))
(.join 380928
(.leaf 17 0x19fcf67b3d9ecf67b3d9dcee773b9dcee773b9c)
(.leaf 17 0x1a1d0e8341a0d068341a0d067f3f9fcfe7f3f9f)))
(.join 485376
(.join 450560
(.leaf 17 0x1a3d1e8f47a2d168b45a2d168b43a1d0e8743a1)
(.leaf 17 0x1a5d2e9749a4d269349a4d269349a3d1e8f47a3))
(.join 520192
(.leaf 17 0x1a6d369b4da6d369b4da6d36974ba5d2e974ba5)
(.leaf 17 0x1a7d3e9f4fa6d369b4fa7d3e9f4da6d369b4fa7)))))
theorem cert11 : stopOK data11 cut11 = true := by decide +kernel
def cut12 : Tree := (.join 317440
(.join 157696
(.join 77824
(.join 36864
(.leaf 19 0xf870321609844200e86830160a04c1c0e32180b858)
(.leaf 20 0x482311084401f0f074381b0d06430170ae532792c8e43))
(.join 116736
(.leaf 19 0x37db6d66933994c6612f972b558ab552a550a753294)
(.leaf 20 0x994ba552691476331588c361304803f1f0f477badcee3)))
(.join 237568
(.join 196608
(.leaf 19 0x60afd7abadc6db69b2d82b958aa5429947a1cfe7737)
(.leaf 20 0xc964b2592c964b2391c8e472391c86432190c863b1586))
(.join 276480
(.leaf 19 0x65b2b95cae572b95ca6532994ca6532793c9e4f2793)
(.leaf 20 0xcce633198cc6633198cbe5f2f97cbe5f2f96cb65b2d96))))
(.join 477184
(.join 397312
(.join 356352
(.leaf 19 0x66f379bcde6f379acd66b359acd66b3599cce673399)
(.leaf 20 0xcf67b3d9ecee773b9dcee773b9cce673399cce673399b))
(.join 436224
(.leaf 19 0x68341a0d068341a0cfe7f3f9fcfe7f3f9fcf67b3d9e)
(.leaf 20 0xd1e8f45a2d168b45a2d168b43a1d0e8743a1d0e8741a0)))
(.join 557056
(.join 516096
(.leaf 19 0x6974ba5d269349a4d269349a4d268f47a3d1e8f47a3)
(.leaf 20 0xd3e9b4da6d369b4da6d369b4da6d2e974ba5d2e974ba5))
(.join 595968
(.leaf 19 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 20 0xd46a351a8d3e9f4fa8d46a34fa7d3e9f4fa8d3e9f4fa7)))))
theorem cert12 : stopOK data12 cut12 = true := by decide +kernel
def cut13 : Tree := (.join 358400
(.join 178176
(.join 88064
(.join 43008
(.leaf 22 0x9647208ec6c301509444200e86830160a04c1c0d32180b858)
(.leaf 22 0x148a04e26128904622108803d9dce66f3599cc65f2d95ca64f))
(.join 133120
(.leaf 22 0x1fefb7bbc9dcea73389bcda6ab459ac962b057ab95aac158a8)
(.leaf 22 0x2b556a953a9546a0cf6733598cb6512490472311487c2e0f03)))
(.join 268288
(.join 223232
(.leaf 22 0x31f8fc7e3f1f8ec763b1d8ec6e230980be5e2e96fb5d9ec75f)
(.leaf 22 0x32793c964b2592c964b2591c8e472391c8e432190c8643218f))
(.join 313344
(.leaf 22 0x32d96cb65b2b95cae572b95cae532994ca6532994c9e4f2793)
(.leaf 22 0x33399cce673398cc6633198cc6632f97cbe5f2f97cbe5b2d96))))
(.join 538624
(.join 448512
(.join 403456
(.leaf 22 0x3399cce66f379bcde6f379bcde6b359acd66b359acd6673399)
(.leaf 22 0x33d9ecf67b3d9ecf67b3b9dcee773b9dcee773b9cce673399c))
(.join 493568
(.leaf 22 0x343a1d0e8341a0d068341a0d06833f9fcfe7f3f9fcfe7f3f9e)
(.leaf 22 0x347a3d1e8f47a3d1e8b45a2d168b45a2d168b43a1d0e8743a1)))
(.join 628736
(.join 583680
(.leaf 22 0x34ba5d2e974ba5d2e974ba4d269349a4d269349a4d268f47a3)
(.leaf 22 0x34fa7d3e9f4fa7d3e9f4da6d369b4da6d369b4da6d369b4da5))
(.join 673792
(.leaf 22 0x351a8d46a351a8d46a351a8d46a351a8d46a351a8d3e9f4fa7)
(.leaf 22 0x353a9d46a351a8d46a751a8d46a351a8d46a351a8d46a351a8)))))
theorem cert13 : stopOK data13 cut13 = true := by decide +kernel
def cut14 : Tree := (.join 407552
(.join 202752
(.join 100352
(.join 49152
(.leaf 25 0x572993c92441f8e4682e1409444200e86830160a04c1c0d32180b858)
(.leaf 25 0xbc5c2d160ac54291409c4ba4d1e8b43a0cfe7b3b9ccde6b3398cbe5b))
(.join 151552
(.leaf 25 0x1238fc6e2f128742a0d027f3e9ecf176ba5cae16eb65aad16632188c0)
(.leaf 25 0x18bc3e0efd7abb5cadd6ab3586bb59aad469b48a250279389a4c25727)))
(.join 305152
(.join 253952
(.leaf 25 0x190c86431f8fc7e3f1f8fc7e3b1d8ec763b1d8dc6e371b8dc6e33198c)
(.leaf 25 0x194c9e4f2793c9e4f2792c964b2592c964b2391c8e472391c8e432190))
(.join 356352
(.leaf 25 0x197cbe5f2d96cb65b2d96cb65b2b95cae572b95cae572994ca6532994)
(.leaf 25 0x19acd66b3599cce673399cce673398cc6633198cc6633198cbe5f2f97))))
(.join 612352
(.join 509952
(.join 458752
(.leaf 25 0x19dcee77399cce673399cce673399bcde6f379bcde6f379bcd66b359a)
(.leaf 25 0x19fcfe7f3f9fcfe7f3f9fcf67b3d9ecf67b3d9ecf6773b9dcee773b9d))
(.join 561152
(.leaf 25 0x1a2d168b45a2d0e8743a1d0e8743a1d0e8741a0d068341a0d0683419f)
(.leaf 25 0x1a4d269349a4d269349a4d1e8f47a3d1e8f47a3d1e8f45a2d168b45a2)))
(.join 714752
(.join 663552
(.leaf 25 0x1a6d369b4da6d369b4da6d369b4da5d2e974ba5d2e974ba5d2e9749a4)
(.leaf 25 0x1a8d46a351a8d46a351a8d469f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa6))
(.join 765952
(.leaf 25 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d46a351a8)
(.leaf 25 0x1aad4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)))))
theorem cert14 : stopOK data14 cut14 = true := by decide +kernel
def cut15 : Tree := (.join 464896
(.join 231424
(.join 114688
(.join 55296
(.leaf 28 0x3197cb656289308e421e0dc622c1409444200e86830160a04c1c0d32180b858)
(.leaf 29 0xd86a34198c86230178b759abd56a751a7d369749a3d1687419fcf677399bcd667))
(.join 172032
(.leaf 28 0xa5d1e873f9dcde652e9549a451e8d45a230d84c1602fd7cbd5e2ed74391c0dc)
(.leaf 29 0x18cc6633198cc6633178bc5e2f178bc5e270b81bede6eb71b65a2c960ae562a94f)))
(.join 348160
(.join 288768
(.leaf 28 0xc86432190c8643218fc7e3f1f8fc7e3f1f8ec763b1d8ec76371b8dc6e371b8d)
(.leaf 29 0x194ca6532994ca6532793c9e4f2793c9e4b2592c964b2592c96472391c8e472391))
(.join 405504
(.leaf 28 0xcc6632f97cbe5f2f97cbe5f2d96cb65b2d96cb65b2d95cae572b95cae572b94)
(.leaf 29 0x19bcde6f359acd66b359acd66b359acce673399cce673399cce633198cc6633198))))
(.join 698368
(.join 581632
(.join 522240
(.leaf 28 0xcf6773b9dcee773b9dcee773b9dce673399cce673399cce673379bcde6f379b)
(.leaf 29 0x1a0d068341a0d068341a0d067f3f9fcfe7f3f9fcfe7f3f9ecf67b3d9ecf67b3d9e))
(.join 638976
(.leaf 28 0xd1e8f47a3d1e8b45a2d168b45a2d168b45a2d0e8743a1d0e8743a1d0e8743a0)
(.leaf 29 0x1a5d2e974ba5d2e974ba5d2e9749a4d269349a4d269349a4d269347a3d1e8f47a3)))
(.join 815104
(.join 755712
(.leaf 28 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9b4da6d369b4da6d369b4da6d369b4ba5)
(.leaf 29 0x1a9d4ea753a9d4ea753a9d4ea753a8d46a351a8d46a351a8d46a351a8d46a351a7))
(.join 872448
(.leaf 28 0xd56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55a9d4ea753a9)
(.leaf 29 0x1aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)))))
theorem cert15 : stopOK data15 cut15 = true := by decide +kernel
def cut16 : Tree := (.join 530432
(.join 264192
(.join 131072
(.join 63488
(.leaf 32 0x399b8d46631174b053279288a3f1d0d45e2b1409444200e86830160a04c1c0d32180b858)
(.join 96256
(.leaf 16 0x59abd56a751a7d369749a3d1687419fcf677)
(.leaf 17 0xf87a3c1d8e872381b8d869b3d96c761afd76b7)))
(.join 196608
(.leaf 32 0xbe5dee76fb5d9ec75fadd5aa54ea551a853e9d4d6632d94c96431d8cc56230c8441200fc)
(.join 229376
(.leaf 16 0xc5e2f158ac562b158ac56271389c4e230980)
(.leaf 17 0x18dc6e371b8cc6633198cc6633178bc5e2f178b))))
(.join 397312
(.join 329728
(.leaf 32 0xc8e472391c8e432190c86432190c863f1f8fc7e3f1f8fc7e3b1d8ec763b1d8ec6e371b8d)
(.join 362496
(.leaf 16 0xc9e4f2793c9e4b2592c964b2592c96472391)
(.leaf 17 0x195cae572b95ca6532994ca6532994ca64f2793)))
(.join 462848
(.leaf 32 0xcc6633198cc6633198cc6632f97cbe5f2f97cbe5f2f96cb65b2d96cb65b2d96cae572b95)
(.join 495616
(.leaf 16 0xcd66b359acd66b3399cce673399cce673399)
(.leaf 17 0x19cce66f379bcde6f379bcde6f379bcd66b359a)))))
(.join 796672
(.join 663552
(.join 595968
(.leaf 32 0xcfe7b3d9ecf67b3d9ecf67b3d9ecee773b9dcee773b9dcee773b9cce673399cce673399c)
(.join 628736
(.leaf 16 0xd068341a0d06833f9fcfe7f3f9fcfe7f3f9f)
(.leaf 17 0x1a1d0e8743a1d0e8743a1d0e8741a0d068341a0)))
(.join 729088
(.leaf 32 0xd269349a4d269347a3d1e8f47a3d1e8f47a3d1e8f47a2d168b45a2d168b45a2d168b45a1)
(.join 761856
(.leaf 16 0xd2e974ba5d2e974ba5d2e9349a4d269349a4)
(.leaf 17 0x1a6d369b4da6d369b4da6d369b4da5d2e974ba5))))
(.join 929792
(.join 862208
(.leaf 32 0xd46a351a8d46a351a8d46a351a8d46a351a7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4da6)
(.join 894976
(.leaf 16 0xd4ea753a9d4ea753a9d4ea753a9d4ea751a8)
(.leaf 17 0x1aad56ab55aad56ab55aad56ab55aad4ea753a9)))
(.join 995328
(.leaf 32 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd56ab57abd5eaf55aad56ab55aa)
(.join 1028096
(.leaf 16 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 17 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))))))
theorem cert16 : stopOK data16 cut16 = true := by decide +kernel
def cut17 : Tree := (.join 604160
(.join 301056
(.join 149504
(.join 73728
(.join 34816
(.leaf 18 0x5c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 19 0x219047e3d1d8e26d34190be5b2b1449847210f47033))
(.join 110592
(.leaf 18 0x19ecb63b0d7ebb5bacd5eab53a8d3e9b4b2491c8a)
(.leaf 19 0x4723114884321104803f1f0f377badcee36fb6daed3)))
(.join 225280
(.join 186368
(.leaf 18 0x2cd62af566ab51a6d268b419ece66b30964a24920)
(.leaf 19 0x6271389c4e231188c46231188c3e0afd7abb5cadd6a))
(.join 262144
(.leaf 18 0x3178bc5e2f178ac562b158ac562b1589c4e271389)
(.leaf 19 0x6371b8dc6e371b8dc6e33198cc6633198cc662f178b))))
(.join 452608
(.join 376832
(.join 337920
(.leaf 18 0x32190c7e3f1f8fc7e3f1f8fc763b1d8ec763b1d8e)
(.leaf 19 0x64b2592c8e472391c8e472391c8e432190c86432190))
(.join 413696
(.leaf 18 0x32994ca64f2793c9e4f2793c9e4f2592c964b2592)
(.leaf 19 0x65b2d96cae572b95cae572b95cae572994ca6532994)))
(.join 528384
(.join 489472
(.leaf 18 0x32f97cbe5f2f97cbe5f2f97cbe5b2d96cb65b2d96)
(.leaf 19 0x6673399cce673399cce673198cc6633198cc6633198))
(.join 565248
(.leaf 18 0x3379bcde6f359acd66b359acd66b359acd66b3399)
(.leaf 19 0x673399cce673399cce673399cce66f379bcde6f379b)))))
(.join 907264
(.join 755712
(.join 679936
(.join 641024
(.leaf 18 0x33d9ecf67b3d9ecee773b9dcee773b9dcee773b9d)
(.leaf 19 0x6833f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9e))
(.join 716800
(.leaf 18 0x343a1d0e8743a1d068341a0d068341a0d068341a0)
(.leaf 19 0x68b45a2d168b45a2d168b45a2d168743a1d0e8743a1)))
(.join 831488
(.join 792576
(.leaf 18 0x349a4d1e8f47a3d1e8f47a3d1e8f47a3d1e8f45a2)
(.leaf 19 0x6974ba5d2e974ba4d269349a4d269349a4d269349a4))
(.join 868352
(.leaf 18 0x34da6d369b4da6d369b4da5d2e974ba5d2e974ba5)
(.leaf 19 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9b4da6d369b4da6))))
(.join 1058816
(.join 983040
(.join 944128
(.leaf 18 0x351a8d46a351a8d46a351a8d46a351a8d3e9f4fa7)
(.leaf 19 0x6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8))
(.join 1019904
(.leaf 18 0x355aad56ab55aad56ab55aad56ab55aad56ab53a9)
(.leaf 19 0x6af57abd5eaf57abd5eaf57abd5eaf57aad56ab55aa)))
(.join 1134592
(.join 1095680
(.leaf 18 0x359acd66b357abd5eb359acd5eaf57abd5eaf57ab)
(.leaf 19 0x6b359acd66b359acd66b359acd66b359acd66b359ac))
(.join 1171456
(.leaf 18 0x359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 19 0x6b359acd66b359acd66b359acd66b359acd66b359ac))))))
theorem cert17 : stopOK data17 cut17 = true := by decide +kernel
def cut18 : Tree := (.join 686080
(.join 342016
(.join 169984
(.join 83968
(.join 40960
(.leaf 21 0x3b1b0c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 21 0x9a4b2491c8a43204fa783a1bcd66631174b054279288a40))
(.join 126976
(.leaf 21 0xef75b9dc6df6db5da6cf65b1d86bf5dad964ae55299449e)
(.leaf 21 0x144a04f27134984b25124904722f1387c2e0f037fbedeef3)))
(.join 256000
(.join 212992
(.leaf 21 0x187c3e1f0f87c2e06fb79badc6db69b2d86bb59aa5429948)
(.leaf 21 0x189c4e271389c4e271188c46231188c46231187c3e1f0f87))
(.join 299008
(.leaf 21 0x18cc5e2f178bc5e2f178bc5e2b158ac562b158ac562b1389)
(.leaf 21 0x18ec763b1d8ec6e371b8dc6e371b8dc6e33198cc6633198c))))
(.join 514048
(.join 428032
(.join 385024
(.leaf 21 0x190c86432190c8643218fc7e3f1f8fc7e3f1f8fc763b1d8e)
(.leaf 21 0x192c964b2592c964b2592c96472391c8e472391c8e472190))
(.join 471040
(.leaf 21 0x195ca6532994ca6532994ca6532793c9e4f2793c9e4f2793)
(.leaf 21 0x196cb65b2d96cb65b2d96cb65b2b95cae572b95cae572b95)))
(.join 600064
(.join 557056
(.leaf 21 0x198cc6633198cc6633198cc65f2f97cbe5f2f97cbe5f2f97)
(.leaf 21 0x19acd66b359acd66b3399cce673399cce673399cce673198))
(.join 643072
(.leaf 21 0x19cce673379bcde6f379bcde6f379bcde6f359acd66b359a)
(.leaf 21 0x19dcee773b9dcee773b9dcee77399cce673399cce673399c)))))
(.join 1030144
(.join 858112
(.join 772096
(.join 729088
(.leaf 21 0x19fcfe7f3f9fcfe7b3d9ecf67b3d9ecf67b3d9ecf67b3b9d)
(.leaf 21 0x1a0d068341a0d068341a0d068341a0cfe7f3f9fcfe7f3f9f))
(.join 815104
(.leaf 21 0x1a2d168b45a2d168743a1d0e8743a1d0e8743a1d0e8743a0)
(.leaf 21 0x1a3d1e8f47a3d1e8f47a3d1e8f47a2d168b45a2d168b45a2)))
(.join 944128
(.join 901120
(.leaf 21 0x1a5d269349a4d269349a4d269349a4d269349a4d1e8f47a3)
(.leaf 21 0x1a6d369b4da6d2e974ba5d2e974ba5d2e974ba5d2e974ba5))
(.join 987136
(.leaf 21 0x1a7d3e9f4fa7d3e9f4fa7d369b4da6d369b4da6d369b4da6)
(.leaf 21 0x1a8d46a351a8d46a351a8d46a351a7d3e9f4fa7d3e9f4fa7))))
(.join 1202176
(.join 1116160
(.join 1073152
(.leaf 21 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8d46a351a8)
(.leaf 21 0x1aad56ab55aad56ab55aad56ab55aad56ab55aad4ea753a9))
(.join 1159168
(.leaf 21 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57aad56ab55aa)
(.leaf 21 0x1acd66b359acd66b359acd66b359acd5eaf57abd5eaf57ab)))
(.join 1288192
(.join 1245184
(.leaf 21 0x1add6eb75bacd66b359add66b359acd66b359acd66b359ac)
(.leaf 21 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb759ac))
(.join 1331200
(.leaf 21 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 21 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad))))))
theorem cert18 : stopOK data18 cut18 = true := by decide +kernel
def cut19 : Tree := (.join 776192
(.join 387072
(.join 192512
(.join 94208
(.join 45056
(.leaf 23 0x10c7c391a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 24 0x572a94ca24f2692a9146a21087f3d9d8e46d34990be5b2b1449a48))
(.join 143360
(.leaf 24 0x87c2e0f037fbedeef377badcee36fb6dacd2673298cc25f2e96cb2)
(.leaf 24 0xb85b2d164b0572b154a85329144a04ee6f3397cae4f238fc6e2f13)))
(.join 288768
(.join 239616
(.leaf 23 0x61f0f87c3e1f0f87c361b0d86c361b0d86c361b0d85c0df2f174)
(.leaf 24 0xc4e271389c4e271389c4e271188c46231188c46231188c3e1f0f87))
(.join 337920
(.leaf 24 0xc6633198cc662f178bc5e2f178bc5e2f178ac562b158ac562b158a)
(.leaf 24 0xc7e3b1d8ec763b1d8ec763b1b8dc6e371b8dc6e371b8dc6633198c))))
(.join 581632
(.join 483328
(.join 434176
(.leaf 23 0x6472391c8e432190c86432190c8643218fc7e3f1f8fc7e3f1f8f)
(.leaf 24 0xc9e4f2793c9e4f2592c964b2592c964b2592c96472391c8e472391))
(.join 532480
(.leaf 24 0xcae572b95cae572b95ca6532994ca6532994ca6532993c9e4f2793)
(.leaf 24 0xcbe5f2f97cbe5f2f97cb65b2d96cb65b2d96cb65b2d96cb6572b95)))
(.join 677888
(.join 628736
(.leaf 23 0x6673399cce673398cc6633198cc6633198cc6633198cbe5f2f97)
(.leaf 24 0xcde6f379bcd66b359acd66b359acd66b359acd6673399cce673399))
(.join 727040
(.leaf 24 0xce673399cce673399cce673399cce673379bcde6f379bcde6f379b)
(.leaf 24 0xcf67b3d9ecf67b3d9ecf67b3b9dcee773b9dcee773b9dcee773b9d)))))
(.join 1165312
(.join 970752
(.join 872448
(.join 823296
(.leaf 23 0x68341a0d067f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcf67b3d9e)
(.leaf 24 0xd0e8743a1d0e8743a1d0e8743a1d068341a0d068341a0d068341a0))
(.join 921600
(.leaf 24 0xd1e8f47a3d168b45a2d168b45a2d168b45a2d168b45a2d0e8743a1)
(.leaf 24 0xd269349a4d269349a4d269349a3d1e8f47a3d1e8f47a3d1e8f47a3)))
(.join 1067008
(.join 1017856
(.leaf 23 0x6974ba5d2e974ba5d2e974ba5d2e974ba5d2e9349a4d269349a4)
(.leaf 24 0xd3e9f4fa6d369b4da6d369b4da6d369b4da6d369b4da6d369b4ba5))
(.join 1116160
(.leaf 24 0xd46a351a8d46a351a7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 24 0xd4ea753a9d4ea753a9d4ea753a8d46a351a8d46a351a8d46a351a8))))
(.join 1359872
(.join 1261568
(.join 1212416
(.leaf 23 0x6ab55aad56ab55aad56ab55aad56ab53a9d4ea753a9d4ea753a9)
(.leaf 24 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd56ab55aad56ab55aa))
(.join 1310720
(.leaf 24 0xd66b359acd66b359acd66b359acd66b359abd5eaf57abd5eaf57ab)
(.leaf 24 0xd6eb75badd6eb75badd6eb75bacd66b359acd66b359acd66b359ac)))
(.join 1456128
(.join 1406976
(.leaf 23 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 24 0xd76bb5daed76bb5daed76bb5daed76b75baed76bb5dadd6eb75bae))
(.join 1505280
(.leaf 24 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 24 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))))))
theorem cert19 : stopOK data19 cut19 = true := by decide +kernel
def cut20 : Tree := (.join 874496
(.join 436224
(.join 217088
(.join 106496
(.join 51200
(.leaf 26 0x9e4b2310478381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 27 0x31984be5d2d964ae55295429c4c24d1e8a43208fa793a1c0d66631174b254))
(.join 161792
(.leaf 27 0x4ce5f2b93c8e3f1b8bc4e1f0b83c0dfefb7b3c9dcea73389bcda6b3499cca)
(.leaf 27 0x6170b85c2e170b85c2602f978ba5c2d968b1d7eb757a9d3e9747a1cfe7737)))
(.join 325632
(.join 270336
(.leaf 26 0x30f87c3e1f0f87c3e1f0f87c361b0d86c361b0d86c361b0d86c361b0b85)
(.leaf 27 0x62b158ac56271389c4e271389c4e271388c46231188c46231188c46230f87))
(.join 380928
(.leaf 27 0x633198cc6633198cc6633198cc5e2f178bc5e2f178bc5e2f158ac562b158a)
(.leaf 27 0x63f1f8fc7e3f1f8ec763b1d8ec763b1d8ec763b1b8dc6e371b8dc6e371b8d))))
(.join 655360
(.join 544768
(.join 489472
(.leaf 26 0x32391c8e472391c8e472391c8e432190c86432190c86432190c7e3f1f8f)
(.leaf 27 0x6532994c9e4f2793c9e4f2793c9e4f2793c964b2592c964b2592c964b2591))
(.join 600064
(.leaf 27 0x65b2d96cb65b2b95cae572b95cae572b95cae572994ca6532994ca6532994)
(.leaf 27 0x6633198cc6632f97cbe5f2f97cbe5f2f97cbe5f2f97cb65b2d96cb65b2d96)))
(.join 763904
(.join 708608
(.leaf 26 0x3359acd6673399cce673399cce673399cce673398cc6633198cc6633198)
(.leaf 27 0x66f379bcde6f379bcde6f379bcde6f379bcd66b359acd66b359acd66b359a))
(.join 819200
(.leaf 27 0x6773b9dcee773b9dcee773b9dcee77399cce673399cce673399cce673399c)
(.leaf 27 0x67f3f9fcfe7f3f9fcfe7b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf6773b9d)))))
(.join 1312768
(.join 1093632
(.join 983040
(.join 927744
(.leaf 26 0x343a0d068341a0d068341a0d068341a0d068341a0cfe7f3f9fcfe7f3f9f)
(.leaf 27 0x68b45a2d168b45a2d168b45a2d0e8743a1d0e8743a1d0e8743a1d0e8743a1))
(.join 1038336
(.leaf 27 0x69347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8b45a2d168b45a2)
(.leaf 27 0x6974ba5d2e974ba5d2e9749a4d269349a4d269349a4d269349a4d269349a4)))
(.join 1202176
(.join 1146880
(.leaf 26 0x34da6d369b4da6d369b4da6d369b4da6d36974ba5d2e974ba5d2e974ba5)
(.leaf 27 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4da6d369b4da6))
(.join 1257472
(.leaf 27 0x6a753a9d4ea351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a7)
(.leaf 27 0x6ab55aad56ab55aad56a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))))
(.join 1531904
(.join 1421312
(.join 1366016
(.leaf 26 0x357abd5eaf57abd5eaf57abd5eab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 27 0x6b359acd66b359acd66b359acd66b357abd5eaf57abd5eaf57abd5eaf57ab))
(.join 1476608
(.leaf 27 0x6b75badd6eb75badd6eb75badd6eb359acd66b359acd66b359acd66b359ac)
(.leaf 27 0x6bb5daed76bb5daed76b75badd6eb75badd6eb75badd6eb75badd6eb75bad)))
(.join 1640448
(.join 1585152
(.leaf 26 0x35daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 27 0x6bb5fafd7ebf5faed76bb5fafd7ebb5daed76bb5daed76bb5daed76bb5dae))
(.join 1695744
(.leaf 27 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 27 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))))))
theorem cert20 : stopOK data20 cut20 = true := by decide +kernel
def cut21 : Tree := (.join 989184
(.join 493568
(.join 245760
(.join 120832
(.join 59392
(.leaf 30 0xc05b2b9489c49220fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 30 0x1c4de6d359a4ce6531984be5cad560ac5428d3e9a4b2451a8942200f677391b8d265))
(.join 182272
(.leaf 30 0x2b757a9d3e9747a1cfe773799cbe572791c7e35168943a1506813f9f4f6793b9d4e6)
(.leaf 31 0x6170b85c2e170b85c2e170b85c2e170b85c2e170b85c2613077fbdddee76fb5d9ec75f)))
(.join 368640
(.join 307200
(.leaf 30 0x31188c461f0f87c3e1f0f87c3e1f0f87c3e1f0d86c361b0d86c361b0d86c361b0d86)
(.leaf 30 0x3158ac562b158ac562b158ac4e271389c4e271389c4e271388c46231188c46231188))
(.join 430080
(.leaf 30 0x31b8dc6e371b8dc6e33198cc6633198cc6633198cc5e2f178bc5e2f178bc5e2f178a)
(.leaf 31 0x6432190c863f1f8fc7e3f1f8fc7e3f1f8fc763b1d8ec763b1d8ec763b1d8ec6e371b8d))))
(.join 741376
(.join 616448
(.join 555008
(.leaf 30 0x32592c964b2592c964b2591c8e472391c8e472391c8e472391c86432190c86432190)
(.leaf 30 0x32994ca6532994ca6532994ca6532994c9e4f2793c9e4f2793c9e4f2793c9e4b2592))
(.join 677888
(.leaf 30 0x32f97cb65b2d96cb65b2d96cb65b2d96cb65b2d95cae572b95cae572b95cae572b95)
(.leaf 31 0x6673399cce633198cc6633198cc6633198cc6633198cbe5f2f97cbe5f2f97cbe5f2f97)))
(.join 864256
(.join 802816
(.leaf 30 0x3379bcd66b359acd66b359acd66b359acd66b359acce673399cce673399cce673399)
(.leaf 30 0x3399cce673399cce673399cce673399cce673379bcde6f379bcde6f379bcde6f379b))
(.join 925696
(.leaf 30 0x33d9ecf67b3d9ecf67b3d9ecf67b3d9ecee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 31 0x68341a0d068341a0d0683419fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcf67b3d9e)))))
(.join 1484800
(.join 1236992
(.join 1112064
(.join 1050624
(.leaf 30 0x345a2d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a0d068341a0d068341a0)
(.leaf 30 0x347a3d1e8f47a3d1e8f47a3d1e8f45a2d168b45a2d168b45a2d168b45a2d168b45a2))
(.join 1173504
(.leaf 30 0x34ba4d269349a4d269349a4d269349a4d269349a4d269349a4d1e8f47a3d1e8f47a3)
(.leaf 31 0x69b4da6d369b4da6d369b4da5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)))
(.join 1359872
(.join 1298432
(.leaf 30 0x34fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa6d369b4da6d369b4da6d369b4da6)
(.leaf 30 0x351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a34fa7d3e9f4fa7))
(.join 1421312
(.leaf 30 0x355aad56ab55a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 31 0x6af57abd5eaf57abd5eaf57aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa))))
(.join 1732608
(.join 1607680
(.join 1546240
(.leaf 30 0x359acd66b359acd66b359acd66b359abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 30 0x35badd6eb75badd6eb75badd6eb75badd6eb759acd66b359acd66b359acd66b359ac))
(.join 1669120
(.leaf 30 0x35daed76bb5daed76bb5daed76bb5dadd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 31 0x6bf5fafd7ebf5fafd7ebf5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)))
(.join 1855488
(.join 1794048
(.leaf 30 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 30 0x35fafd86c35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 1916928
(.leaf 30 0x361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86bf61b0d86c361af)
(.leaf 31 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0))))))
theorem cert21 : stopOK data21 cut21 = true := by decide +kernel
def cut22 : Tree := (.join 1120256
(.join 559104
(.join 278528
(.join 137216
(.join 67584
(.join 32768
(.leaf 17 0x2b1409444200e86830160a04c1c0d32180b858)
(.leaf 17 0x703619cc65e2d154a04c239087e3c1c0d4642e))
(.join 102400
(.leaf 17 0xbc5bacd5caa532853a984a23d1687411f8f275)
(.leaf 17 0x1027f3e9ecf2773a9cce26f369acd266b2588c0)))
(.join 206848
(.join 172032
(.leaf 17 0x147a1cfa7536994ba55269147a35168943a1506)
(.leaf 17 0x184c260eff7bbbdcedf6bb3d8ebf5babd4e9f4b))
(.join 241664
(.leaf 17 0x185c2e170b85c26130984c26130984c26130984)
(.leaf 18 0x30d86c36170b85c2e170b85c2e170b85c2e170b85))))
(.join 417792
(.join 348160
(.join 313344
(.leaf 17 0x187c3e1f0f86c361b0d86c361b0d86c361b0d86)
(.leaf 17 0x188c46231188c46231187c3e1f0f87c3e1f0f87))
(.join 382976
(.leaf 17 0x189c4e271389c4e271389c4e271388c46231188)
(.leaf 17 0x18bc5e2f178bc562b158ac562b158ac562b158a)))
(.join 487424
(.join 452608
(.leaf 17 0x18cc6633198cc6633198cc662f178bc5e2f178b)
(.leaf 17 0x18ec763b1b8dc6e371b8dc6e371b8dc6e37198c))
(.join 522240
(.leaf 17 0x18fc7e3f1f8fc7e3f1f8ec763b1d8ec763b1d8e)
(.leaf 18 0x32190c86432190c86432190c8643218fc7e3f1f8f)))))
(.join 839680
(.join 698368
(.join 628736
(.join 593920
(.leaf 17 0x192c964b2391c8e472391c8e472391c8e472391)
(.leaf 17 0x193c9e4f2793c9e4f2592c964b2592c964b2592))
(.join 663552
(.leaf 17 0x194ca6532994ca6532994ca64f2793c9e4f2793)
(.leaf 17 0x195cae572b95cae572b95cae572b94ca6532994)))
(.join 768000
(.join 733184
(.leaf 17 0x196cb65b2d96cb65b2d96cb65b2d96cb6572b95)
(.leaf 17 0x197cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f96))
(.join 802816
(.leaf 17 0x198cc6633198cc6633198cc6633198cc6633198)
(.leaf 18 0x33599cce673399cce673399cce673399cce673399))))
(.join 978944
(.join 909312
(.join 874496
(.leaf 17 0x19bcd66b359acd66b359acd66b359acd66b359a)
(.leaf 17 0x19ccde6f379bcde6f379bcde6f379bcde6f379b))
(.join 944128
(.leaf 17 0x19dce673399cce673399cce673399cce673399c)
(.leaf 17 0x19dcee773b9dcee773b9dcee773b9dcee773b9d)))
(.join 1048576
(.join 1013760
(.leaf 17 0x19ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e)
(.leaf 17 0x19fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9e))
(.join 1083392
(.leaf 17 0x1a0d068341a0d068341a0d0683419fcfe7f3f9f)
(.leaf 18 0x343a1d0e8743a1d0e8743a1d068341a0d068341a0))))))
(.join 1681408
(.join 1400832
(.join 1259520
(.join 1189888
(.join 1155072
(.leaf 17 0x1a2d168b45a2d168743a1d0e8743a1d0e8743a1)
(.leaf 17 0x1a3d1e8b45a2d168b45a2d168b45a2d168b45a2))
(.join 1224704
(.leaf 17 0x1a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 17 0x1a4d269349a4d269349a4d269349a4d268f47a3)))
(.join 1329152
(.join 1294336
(.leaf 17 0x1a5d2e974ba5d2e9749a4d269349a4d269349a4)
(.leaf 17 0x1a6d2e974ba5d2e974ba5d2e974ba5d2e974ba5))
(.join 1363968
(.leaf 17 0x1a6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 18 0x34fa7d3e9f4fa7d3e9f4fa7d3e9b4da6d369b4da6))))
(.join 1540096
(.join 1470464
(.join 1435648
(.leaf 17 0x1a8d469f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 17 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8))
(.join 1505280
(.leaf 17 0x1a9d4ea753a9d4ea753a9d4ea351a8d46a351a8)
(.leaf 17 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)))
(.join 1609728
(.join 1574912
(.leaf 17 0x1aad56ab55aad56ab55aad56ab55aad56ab55a9)
(.leaf 17 0x1abd5eaf57abd56ab55aad56ab55aad56ab55aa))
(.join 1644544
(.leaf 17 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 18 0x359acd66b359acd66b359acd66af57abd5eaf57ab)))))
(.join 1961984
(.join 1820672
(.join 1751040
(.join 1716224
(.leaf 17 0x1acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 17 0x1add6eb75badd6eb75badd6eb75badd6eb359ac))
(.join 1785856
(.leaf 17 0x1add6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 17 0x1aed76bb5daed76bb5daed76bb5daed76bb5dae)))
(.join 1890304
(.join 1855488
(.leaf 17 0x1aed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 17 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebb5dae))
(.join 1925120
(.leaf 17 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 18 0x361b0d86c361b0d86c361afd7ebf5fafd7ebf5faf))))
(.join 2101248
(.join 2031616
(.join 1996800
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0))
(.join 2066432
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0)))
(.join 2170880
(.join 2136064
(.leaf 17 0x1b1d8ec363b1d8ec763b0d86c363b1d86c361b0)
(.leaf 17 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 2205696
(.leaf 17 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 18 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)))))))
theorem cert22 : stopOK data22 cut22 = true := by decide +kernel
def cut23 : Tree := (.join 1267712
(.join 632832
(.join 315392
(.join 155648
(.join 75776
(.join 36864
(.leaf 19 0xc85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 19 0x200f877399b8d46530970b053271288c421f8f07035))
(.join 114688
(.leaf 19 0x351a0cb63b097cba5aac558a85227d3696492351285)
(.leaf 20 0x9348a3d1a8b44a1d0a83409fcfa7b3c9dcea72b85bad8)))
(.join 235520
(.join 194560
(.leaf 19 0x5cedf6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a)
(.leaf 20 0xc26130984c26130984c26130984c26130984c1dfef777))
(.join 274432
(.leaf 19 0x6170b85c2e170b85c2e130984c26130984c26130984)
(.leaf 20 0xc361b0d86c361b0d85c2e170b85c2e170b85c2e170b85))))
(.join 473088
(.join 393216
(.join 354304
(.leaf 19 0x61f0f87c3e1f0f87c3e1f0d86c361b0d86c361b0d86)
(.leaf 19 0x6231188c46231188c46231188c46230f87c3e1f0f87))
(.join 432128
(.leaf 19 0x62b158ac562b1389c4e271389c4e271389c4e271388)
(.leaf 20 0xc5e2f178bc5e2f178bc5e2f178bc562b158ac562b158a)))
(.join 552960
(.join 512000
(.leaf 19 0x6371b8dc6e37198cc6633198cc6633198cc6633198b)
(.leaf 20 0xc763b1d8ec763b1d8ec763b1d8ec6e371b8dc6e371b8d))
(.join 591872
(.leaf 19 0x6432190c863f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8e)
(.leaf 20 0xc8e472391c8e472391c8e472190c86432190c86432190)))))
(.join 950272
(.join 790528
(.join 710656
(.join 671744
(.leaf 19 0x64b2592c964b2592c964b2592c964b2591c8e472391)
(.leaf 19 0x6532994c9e4f2793c9e4f2793c9e4f2793c9e4f2792))
(.join 749568
(.leaf 19 0x6572b95cae572b94ca6532994ca6532994ca6532994)
(.leaf 20 0xcb65b2d96cb65b2d96cb65b2b95cae572b95cae572b95)))
(.join 870400
(.join 829440
(.leaf 19 0x65f2f97cbe5f2f97cbe5f2f97cbe5b2d96cb65b2d96)
(.leaf 20 0xcc6633198cc6633198cc6633198cc6633197cbe5f2f97))
(.join 909312
(.leaf 19 0x6673399cce673399cce673399cce673399cce633198)
(.leaf 20 0xcd66b359acd66b359acd66b359acd66b359acd6673399))))
(.join 1107968
(.join 1028096
(.join 989184
(.leaf 19 0x66f379bcde6f379bcde6f379bcde6f379bcde6f379a)
(.leaf 19 0x673399cce673399cce673399cce673399cce673399c))
(.join 1067008
(.leaf 19 0x6773b9dcee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 20 0xcf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9d)))
(.join 1187840
(.join 1146880
(.leaf 19 0x67f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9e)
(.leaf 20 0xd068341a0d068341a0d068341a0d068341a0cfe7f3f9f))
(.join 1226752
(.leaf 19 0x68743a1d0e8743a1d0e8743a1d0e8741a0d068341a0)
(.leaf 20 0xd168b45a2d168b45a2d168b43a1d0e8743a1d0e8743a1))))))
(.join 1902592
(.join 1585152
(.join 1425408
(.join 1345536
(.join 1306624
(.leaf 19 0x68f47a3d1e8f45a2d168b45a2d168b45a2d168b45a2)
(.leaf 19 0x68f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))
(.join 1384448
(.leaf 19 0x69349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 20 0xd2e974ba5d2e974ba5d2e974ba5d2e9749a4d269349a4)))
(.join 1505280
(.join 1464320
(.leaf 19 0x69b4da6d369b4da5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 20 0xd369b4da6d369b4da6d369b4da6d369b4da6d369b4da6))
(.join 1544192
(.leaf 19 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa6)
(.leaf 20 0xd46a351a8d46a351a8d46a34fa7d3e9f4fa7d3e9f4fa7))))
(.join 1742848
(.join 1662976
(.join 1624064
(.leaf 19 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 19 0x6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))
(.join 1701888
(.leaf 19 0x6ab55aad56ab55aad56a753a9d4ea753a9d4ea753a9)
(.leaf 20 0xd56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)))
(.join 1822720
(.join 1781760
(.leaf 19 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eab55aa)
(.leaf 20 0xd66b359acd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))
(.join 1861632
(.leaf 19 0x6b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 20 0xd6eb75badd6eb75badd6eb759acd66b359acd66b359ac)))))
(.join 2220032
(.join 2060288
(.join 1980416
(.join 1941504
(.leaf 19 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 19 0x6bb5daed76bb5daed76bb5daed76bb5dadd6eb75bad))
(.join 2019328
(.leaf 19 0x6bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 20 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebb5dae)))
(.join 2140160
(.join 2099200
(.leaf 19 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 20 0xd86c361b0d86c361b0d86c361b0d86bf5fafd7ebf5faf))
(.join 2179072
(.leaf 19 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 20 0xd8ec763b1d8ec763b0d86c361b0d86c361b0d86c361b0))))
(.join 2377728
(.join 2297856
(.join 2258944
(.leaf 19 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 19 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 2336768
(.leaf 19 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 20 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)))
(.join 2457600
(.join 2416640
(.leaf 19 0x6c763b1d8ecb65b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 20 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b1d96cb65b2))
(.join 2496512
(.leaf 19 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 20 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)))))))
theorem cert23 : stopOK data23 cut23 = true := by decide +kernel
def cut24 : Tree := (.join 1431552
(.join 714752
(.join 356352
(.join 176128
(.join 86016
(.join 40960
(.leaf 21 0x381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 22 0x128904621d067e3d1d4e26c3418cbe5a2b1449a49231087e3c))
(.join 131072
(.leaf 22 0x1eaf0763a1c6df6db59a4ce64b1580bc5c2cd5eaa532893a99)
(.leaf 22 0x29d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409faf9)))
(.join 266240
(.join 221184
(.leaf 22 0x30984c26130783c1e0f0782bf5eaed72b75aacd62af56aad52)
(.leaf 22 0x30984c26130984c26130984c26130984c26130984c26130984))
(.join 311296
(.leaf 22 0x30b85c2e170b85c2e170b85c2e170984c26130984c26130984)
(.leaf 22 0x30d86c361b0d86c361b0d86c36170b85c2e170b85c2e170b85))))
(.join 534528
(.join 444416
(.join 399360
(.leaf 21 0x187c3e1f0f87c3e1f0f87c3e1f0f87c3e1b0d86c361b0d86)
(.leaf 22 0x31389c4e271388c46231188c46231188c46231188c46230f87))
(.join 489472
(.leaf 22 0x3158ac562b158ac562b158ac562b1589c4e271389c4e271389)
(.leaf 22 0x3198cc6633198cc662f178bc5e2f178bc5e2f178bc5e2f178a)))
(.join 624640
(.join 579584
(.leaf 22 0x31d8dc6e371b8dc6e371b8dc6e371b8dc6e33198cc6633198c)
(.leaf 22 0x31f8fc7e3f1f8fc7e3f1d8ec763b1d8ec763b1d8ec763b1d8e))
(.join 669696
(.leaf 22 0x32190c86432190c86432190c86432190c863f1f8fc7e3f1f8f)
(.leaf 22 0x32592c964b2592c8e472391c8e472391c8e472391c8e472391)))))
(.join 1073152
(.join 892928
(.join 802816
(.join 757760
(.leaf 21 0x193c9e4f2793c9e4f2793c9e4f2592c964b2592c964b2592)
(.leaf 22 0x32994ca6532994ca6532994ca6532994ca6532793c9e4f2793))
(.join 847872
(.leaf 22 0x32d96cb6572b95cae572b95cae572b95cae572b95cae572b94)
(.leaf 22 0x32f97cbe5f2f97cb65b2d96cb65b2d96cb65b2d96cb65b2d96)))
(.join 983040
(.join 937984
(.leaf 22 0x33198cc6633198cc6633198cbe5f2f97cbe5f2f97cbe5f2f97)
(.leaf 22 0x33399cce673399cce673399cce673198cc6633198cc6633198))
(.join 1028096
(.leaf 22 0x3359acd66b359acd66b359acd66b359acd6673399cce673399)
(.leaf 22 0x3379bcde6f379bcde6f379bcde6f379bcde6f379acd66b359a))))
(.join 1251328
(.join 1161216
(.join 1116160
(.leaf 21 0x19cce673399cce673399cce673399cce673399cce66f379b)
(.leaf 22 0x33b9dcee773b9dcee773b9dcee773b9dcee773b9dcee73399c))
(.join 1206272
(.leaf 22 0x33d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf6773b9d)
(.leaf 22 0x33f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7b3d9e)))
(.join 1341440
(.join 1296384
(.leaf 22 0x341a0d068341a0d068341a0d068341a0d0683419fcfe7f3f9f)
(.leaf 22 0x343a1d0e8743a1d0e8743a1d0e8743a1d0e8341a0d068341a0))
(.join 1386496
(.leaf 22 0x345a2d168b45a2d168b45a2d168b43a1d0e8743a1d0e8743a1)
(.leaf 22 0x347a3d1e8f47a3d1e8f45a2d168b45a2d168b45a2d168b45a2))))))
(.join 2148352
(.join 1789952
(.join 1609728
(.join 1519616
(.join 1474560
(.leaf 21 0x1a4d269347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 22 0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4))
(.join 1564672
(.leaf 22 0x34ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e9349a4)
(.leaf 22 0x34da6d369b4da6d369b4da6d369b4ba5d2e974ba5d2e974ba5)))
(.join 1699840
(.join 1654784
(.leaf 22 0x34fa7d3e9f4fa6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 22 0x34fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7))
(.join 1744896
(.leaf 22 0x351a8d46a351a8d46a351a8d46a351a8d46a351a8d3e9f4fa7)
(.leaf 22 0x353a9d4ea753a9d4ea751a8d46a351a8d46a351a8d46a351a8))))
(.join 1968128
(.join 1878016
(.join 1832960
(.leaf 21 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 22 0x355aad56ab55aad56ab55aad56ab55aad56ab55aad56a753a9))
(.join 1923072
(.leaf 22 0x357abd5eaf57abd5eab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 22 0x357abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)))
(.join 2058240
(.join 2013184
(.leaf 22 0x359acd66b359acd66b359acd66b359acd66af57abd5eaf57ab)
(.leaf 22 0x35bacd66b359acd66b359acd66b359acd66b359acd66b359ac))
(.join 2103296
(.leaf 22 0x35badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 22 0x35daed76bb5daed76b75badd6eb75badd6eb75badd6eb75bad)))))
(.join 2506752
(.join 2326528
(.join 2236416
(.join 2191360
(.leaf 21 0x1aed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 22 0x35fafd7ebf5fafd7ebf5fafd7ebb5daed76bb5daed76bb5dae))
(.join 2281472
(.leaf 22 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 22 0x361b0d86c361b0d86c361b0d86c361b0d86bf5fafd7ebf5faf)))
(.join 2416640
(.join 2371584
(.leaf 22 0x361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 22 0x363b1d8ec763b1d8ec763b1d86c361b0d86c361b0d86c361b0))
(.join 2461696
(.leaf 22 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 22 0x365b2d96c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))))
(.join 2684928
(.join 2594816
(.join 2549760
(.leaf 21 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 2639872
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)))
(.join 2775040
(.join 2729984
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 22 0x367b3d9ecf67b3d9ecf65b2d96cf67b3d96cb65b2d96cb65b2))
(.join 2820096
(.leaf 22 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 22 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)))))))
theorem cert24 : stopOK data24 cut24 = true := by decide +kernel
def cut25 : Tree := (.join 1611776
(.join 804864
(.join 401408
(.join 198656
(.join 98304
(.join 47104
(.leaf 24 0x210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 25 0xad54a91409b4ba4d1c8a42a04f878399bcd46630974b054281349246))
(.join 147456
(.leaf 24 0x8ac461b0882401f6f779bb9d4e670b75b2d4683318ec35fae96cb1)
(.leaf 25 0x17abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d19)))
(.join 299008
(.join 247808
(.leaf 24 0xc26130984c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f057e)
(.leaf 25 0x184c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 350208
(.leaf 25 0x185c2e170b85c2e170b85c2e170b85c2e170b84c26130984c26130984)
(.leaf 25 0x186c361b0d86c361b0d86c361b0d86c361b0d85c2e170b85c2e170b85))))
(.join 602112
(.join 501760
(.join 450560
(.leaf 24 0xc46231187c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c361b0d86)
(.leaf 25 0x189c4e271389c4e271389c4e271388c46231188c46231188c46231188))
(.join 550912
(.leaf 24 0xc5e2f178bc5e2f158ac562b158ac562b158ac562b158ac56271389)
(.leaf 25 0x18dc6633198cc6633198cc6633198cc6633198bc5e2f178bc5e2f178b)))
(.join 702464
(.join 651264
(.leaf 24 0xc763b1d8ec763b1d8ec76371b8dc6e371b8dc6e371b8dc6e371b8d)
(.leaf 25 0x190c863f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3b1d8ec763b1d8e))
(.join 753664
(.leaf 25 0x191c8e472391c8e472391c8e432190c86432190c86432190c86432190)
(.leaf 25 0x193c964b2592c964b2592c964b2592c964b2592c96472391c8e472391)))))
(.join 1208320
(.join 1005568
(.join 905216
(.join 854016
(.leaf 24 0xca6532994ca6532793c9e4f2793c9e4f2793c9e4f2793c9e4f2793)
(.leaf 25 0x195cae572b95cae572b95cae572b95ca6532994ca6532994ca6532994))
(.join 954368
(.leaf 24 0xcb65b2d96cb65b2d96cb65b2d96cb65b2d96cb6572b95cae572b95)
(.leaf 25 0x198cc65f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5b2d96)))
(.join 1105920
(.join 1054720
(.leaf 24 0xcce673399cce633198cc6633198cc6633198cc6633198cc6633198)
(.leaf 25 0x19acd66b359acd66b359acce673399cce673399cce673399cce673399))
(.join 1157120
(.leaf 25 0x19bcde6f379bcde6f379bcde6f379bcd66b359acd66b359acd66b359a)
(.leaf 25 0x19cce673399cce673399cce673399cce673399bcde6f379bcde6f379b))))
(.join 1409024
(.join 1308672
(.join 1257472
(.leaf 24 0xcee773b9dcee773b9dcee773b9dcee773b9dcee73399cce673399c)
(.leaf 25 0x19ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf6773b9dcee773b9d))
(.join 1357824
(.leaf 24 0xcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9e)
(.leaf 25 0x1a0d068341a0d068341a0d068341a0d068341a0cfe7f3f9fcfe7f3f9f)))
(.join 1509376
(.join 1458176
(.leaf 24 0xd0e8743a1d0e8743a1d0e8743a1d0e8743a0d068341a0d068341a0)
(.leaf 25 0x1a2d168b45a2d168b45a2d168b45a2d0e8743a1d0e8743a1d0e8743a1))
(.join 1560576
(.leaf 25 0x1a3d1e8f47a3d1e8f47a3d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 25 0x1a4d269349a4d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))))))
(.join 2418688
(.join 2015232
(.join 1812480
(.join 1712128
(.join 1660928
(.leaf 24 0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 25 0x1a5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba4))
(.join 1761280
(.leaf 24 0xd369b4da6d369b4da6d369b4da6d369b4da6d36974ba5d2e974ba5)
(.leaf 25 0x1a7d3e9f4fa7d3e9f4fa7d369b4da6d369b4da6d369b4da6d369b4da6)))
(.join 1912832
(.join 1861632
(.leaf 24 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 25 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))
(.join 1964032
(.leaf 25 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8d46a351a8d46a351a8)
(.leaf 25 0x1aad56ab55a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))))
(.join 2215936
(.join 2115584
(.join 2064384
(.leaf 24 0xd56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 25 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57aad56ab55aad56ab55aa))
(.join 2164736
(.leaf 24 0xd66b357abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 25 0x1acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)))
(.join 2316288
(.join 2265088
(.leaf 24 0xd6eb75badd6eb75badd6eb75bacd66b359acd66b359acd66b359ac)
(.leaf 25 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad))
(.join 2367488
(.leaf 25 0x1aed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dadd6eb75bad)
(.leaf 25 0x1afd7ebb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)))))
(.join 2822144
(.join 2619392
(.join 2519040
(.join 2467840
(.leaf 24 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 25 0x1b0d86c361b0d86c35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 2568192
(.leaf 24 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 25 0x1b1d8ec763b1d8ec763b1d8ec761b0d86c361b0d86c361b0d86c361b0)))
(.join 2719744
(.join 2668544
(.leaf 24 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 25 0x1b2d96cb65b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 2770944
(.leaf 25 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 25 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))))
(.join 3022848
(.join 2922496
(.join 2871296
(.leaf 24 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b2d96cb65b2)
(.leaf 25 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 2971648
(.leaf 24 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 25 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)))
(.join 3123200
(.join 3072000
(.leaf 24 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 25 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 3174400
(.leaf 25 0x1b4da6d369b4da6d369b4da6d369b4d9ed369b4da6d367b3d9ed369b3)
(.leaf 25 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)))))))
theorem cert25 : stopOK data25 cut25 = true := by decide +kernel
def cut26 : Tree := (.join 1816576
(.join 907264
(.join 452608
(.join 225280
(.join 110592
(.join 53248
(.leaf 27 0x1349246210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 28 0x62b057ab85a2c156a751279349548a3110833f9ecec72369a4c8602d95ca850))
(.join 167936
(.leaf 28 0x9f4ea6d3196ca649208e462270f85c1a04fe7cbd5e2ec74391bedb6bb499cca)
(.leaf 28 0xc1e0f0783c1e0f0783c1e0f0782bf5eaed72b75aacd62af56aad52a752a8d42)))
(.join 337920
(.join 280576
(.leaf 27 0x6130984c26130984c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 28 0xc26130984c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 395264
(.leaf 28 0xc2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e130984c26130984)
(.leaf 28 0xc3e1f0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d85c2e170b85))))
(.join 679936
(.join 565248
(.join 507904
(.leaf 27 0x6231188c46231188c46231188c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87)
(.leaf 28 0xc562b158ac56271389c4e271389c4e271389c4e271389c4e231188c46231188))
(.join 622592
(.leaf 28 0xc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2b158ac562b158ac562b158a)
(.leaf 28 0xc6e371b8dc6e371b8dc6e371b8dc6633198cc6633198cc6633198cc6633198c)))
(.join 792576
(.join 735232
(.leaf 27 0x63f1f8fc7e3f1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8dc6e371b8d)
(.leaf 28 0xc86432190c86432190c86432190c8643218fc7e3f1f8fc7e3f1f8fc7e3f1f8f))
(.join 849920
(.leaf 28 0xc964b2592c964b2591c8e472391c8e472391c8e472391c8e472391c8e432190)
(.leaf 28 0xc9e4f2793c9e4f2793c9e4f2793c9e4f2793c964b2592c964b2592c964b2592)))))
(.join 1361920
(.join 1134592
(.join 1019904
(.join 962560
(.leaf 27 0x6572b95ca6532994ca6532994ca6532994ca6532994ca6532994c9e4f2793)
(.leaf 28 0xcb65b2d96cb65b2d96cb65b2b95cae572b95cae572b95cae572b95cae572b95))
(.join 1077248
(.leaf 28 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cb65b2d96cb65b2d96cb65b2d96)
(.leaf 28 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6632f97cbe5f2f97)))
(.join 1247232
(.join 1189888
(.leaf 27 0x66b359acd6673399cce673399cce673399cce673399cce673399cce673398)
(.leaf 28 0xcde6f379bcde6f379bcde6b359acd66b359acd66b359acd66b359acd66b359a))
(.join 1304576
(.leaf 28 0xce673399cce673399cce673399cce66f379bcde6f379bcde6f379bcde6f379b)
(.leaf 28 0xcee773b9dcee773b9dcee773b9dcee773b9dce673399cce673399cce673399c))))
(.join 1589248
(.join 1474560
(.join 1417216
(.leaf 27 0x67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3b9dcee773b9dcee773b9d)
(.leaf 28 0xcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9ecf67b3d9e))
(.join 1531904
(.leaf 28 0xd068341a0d068341a0d068341a0d068341a0d0683419fcfe7f3f9fcfe7f3f9f)
(.leaf 28 0xd0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8741a0d068341a0d068341a0)))
(.join 1701888
(.join 1644544
(.leaf 27 0x68b45a2d168b45a2d168b45a2d168b45a2d0e8743a1d0e8743a1d0e8743a1)
(.leaf 28 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8b45a2d168b45a2d168b45a2d168b45a2))
(.join 1759232
(.leaf 28 0xd269349a4d269349a4d268f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 28 0xd2e974ba5d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4))))))
(.join 2725888
(.join 2271232
(.join 2043904
(.join 1929216
(.join 1871872
(.leaf 27 0x6974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 28 0xd369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36974ba5))
(.join 1986560
(.leaf 28 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4da6d369b4da6d369b4da6)
(.leaf 28 0xd46a351a8d46a351a8d469f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)))
(.join 2156544
(.join 2099200
(.leaf 27 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 28 0xd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8))
(.join 2213888
(.leaf 28 0xd56ab55aad56ab55aad56ab55aad56ab55a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 28 0xd5eaf57aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa))))
(.join 2498560
(.join 2383872
(.join 2326528
(.leaf 27 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 28 0xd66b359acd66b359acd66b359acd66b359acd5eaf57abd5eaf57abd5eaf57ab))
(.join 2441216
(.leaf 28 0xd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 28 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)))
(.join 2611200
(.join 2553856
(.leaf 27 0x6bb5daed76bb5daed76bb5daed6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 28 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 2668544
(.leaf 28 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd76bb5daed76bb5dae)
(.leaf 28 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)))))
(.join 3180544
(.join 2953216
(.join 2838528
(.join 2781184
(.leaf 27 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 28 0xd8ec763b1d8ec361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0))
(.join 2895872
(.leaf 28 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 28 0xd96cb65b2d96cb65b2d96c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)))
(.join 3065856
(.join 3008512
(.leaf 27 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 28 0xd9ecb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 3123200
(.leaf 28 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 28 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))))
(.join 3407872
(.join 3293184
(.join 3235840
(.leaf 27 0x6d369b4da6d369b4da6d369b4da6d369b4da6d369b3d9ecf67b3d9ecf67b3)
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 3350528
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)))
(.join 3520512
(.join 3463168
(.leaf 27 0x6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 3577856
(.leaf 28 0xdaed369b5daed769b4da6d369b5da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 28 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)))))))
theorem cert26 : stopOK data26 cut26 = true := by decide +kernel
def cut27 : Tree := (.join 2045952
(.join 1021952
(.join 509952
(.join 253952
(.join 124928
(.join 61440
(.leaf 31 0x16cae54281349246210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 31 0x389bcd96ab4598c8622fd76b6592b952a550a71309347a290c823e9e4e8703599cc45f))
(.join 188416
(.leaf 31 0x59ac55ead55aa34da4d16813c9c4d25f2b93c8a3d1a8b4461b0982401f8f879bbdd6e6)
(.leaf 32 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0afd7abb5cadd6a)))
(.join 380928
(.join 317440
(.leaf 31 0x6130984c26130984c26130984c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 31 0x6130984c26130984c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 444416
(.leaf 31 0x6170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e130984)
(.leaf 32 0xc3e1f0f87c3e1f0f87c3e1b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d85))))
(.join 765952
(.join 636928
(.join 573440
(.leaf 31 0x6271188c46231188c46231188c46231188c46231188c461f0f87c3e1f0f87c3e1f0f87)
(.leaf 31 0x62b158ac562b158ac562b158ac562b158ac4e271389c4e271389c4e271389c4e271389))
(.join 700416
(.leaf 31 0x633198cc6633198cc6633198bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2b158a)
(.leaf 32 0xc763b1d8ec763b1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e33198cc6633198c)))
(.join 892928
(.join 829440
(.leaf 31 0x63f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc763b1d8ec763b1d8ec763b1d8e)
(.leaf 31 0x6472391c8e472391c8e472391c86432190c86432190c86432190c86432190c86432190))
(.join 956416
(.leaf 31 0x64f2592c964b2592c964b2592c964b2592c964b2592c964b2591c8e472391c8e472391)
(.leaf 32 0xca6532994ca6532994ca6532994c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793)))))
(.join 1533952
(.join 1277952
(.join 1148928
(.join 1085440
(.leaf 31 0x6572b95cae572b95cae572b95cae572b95cae572b95cae572994ca6532994ca6532994)
(.leaf 31 0x65f2f97cbe5f2f96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2b95))
(.join 1212416
(.leaf 31 0x6633198cc6633198cc6633198cc6632f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)
(.leaf 32 0xcce673399cce673399cce673399cce673399cce673399cce633198cc6633198cc6633198)))
(.join 1404928
(.join 1341440
(.leaf 31 0x66f379acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd6673399)
(.leaf 31 0x673399cce673399ccde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379b))
(.join 1468416
(.leaf 31 0x6773b9dcee773b9dcee773b9dce673399cce673399cce673399cce673399cce673399c)
(.leaf 32 0xcf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9dcee773b9dcee773b9dcee773b9dcee773b9d))))
(.join 1789952
(.join 1660928
(.join 1597440
(.leaf 31 0x67f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9ecf67b3d9ecf67b3d9e)
(.leaf 31 0x68341a0d068341a0d068341a0d068341a0d0683419fcfe7f3f9fcfe7f3f9fcfe7f3f9f))
(.join 1724416
(.leaf 31 0x68743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a0d068341a0d068341a0d068341a0)
(.leaf 32 0xd168b45a2d168b45a2d168b45a2d168b45a2d168743a1d0e8743a1d0e8743a1d0e8743a1)))
(.join 1916928
(.join 1853440
(.leaf 31 0x68f47a3d1e8f47a3d1e8f47a3d1e8f47a3d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 31 0x69349a4d269349a4d269349a4d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))
(.join 1980416
(.leaf 31 0x6974ba5d2e974ba4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 32 0xd36974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5))))))
(.join 3069952
(.join 2557952
(.join 2301952
(.join 2172928
(.join 2109440
(.leaf 31 0x69b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 31 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4da6d369b4da6))
(.join 2236416
(.leaf 31 0x6a351a8d46a351a8d46a351a8d46a351a8d469f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 32 0xd4ea753a9d4ea751a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)))
(.join 2428928
(.join 2365440
(.leaf 31 0x6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 31 0x6ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55a9d4ea753a9))
(.join 2492416
(.leaf 31 0x6af57abd5eaf57abd5eaf57abd5eaf55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 32 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))))
(.join 2813952
(.join 2684928
(.join 2621440
(.leaf 31 0x6b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ab)
(.leaf 31 0x6b75badd6eb75badd6eb75badd6eb75bacd66b359acd66b359acd66b359acd66b359ac))
(.join 2748416
(.leaf 31 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 32 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed6eb75bad)))
(.join 2940928
(.join 2877440
(.leaf 31 0x6bf5fafd7ebf5fafd7ebb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 31 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 3004416
(.leaf 31 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361afd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 32 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)))))
(.join 3581952
(.join 3325952
(.join 3196928
(.join 3133440
(.leaf 31 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b0d86c361b0)
(.leaf 31 0x6cb63b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 3260416
(.leaf 31 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 32 0xd9ecf67b3d9ecb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)))
(.join 3452928
(.join 3389440
(.leaf 31 0x6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 31 0x6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 3516416
(.leaf 31 0x6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b3d9ecf67b3)
(.leaf 32 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))))
(.join 3837952
(.join 3708928
(.join 3645440
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 3772416
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 32 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)))
(.join 3964928
(.join 3901440
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 4028416
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 32 0xdb6db6db6db6db6db6db6db6db6db6d76bb6db6db6bb5daed76bb6daed76bb5daed76bb5)))))))
theorem cert27 : stopOK data27 cut27 = true := by decide +kernel
def cut28 : Tree := (.join 2308096
(.join 1153024
(.join 575488
(.join 286720
(.join 141312
(.join 69632
(.join 32768
(.leaf 17 0x2b1409444200e86830160a04c1c0d32180b858)
(.leaf 18 0xd4663117cb6572a1409a49231087e3c1c0d4642e))
(.join 104448
(.leaf 17 0xb5582b150a34fa692c9246a2508803d9dce66e)
(.leaf 18 0x206fe7d3d9e2ed74b91c0dc6bb4d9eca633097ab9)))
(.join 212992
(.join 176128
(.leaf 17 0x14ba3d0e7d3a9b4ca5b2992c8639188a43e1707)
(.leaf 18 0x30783c1e0f0782bf5eaed71b6da6cb60ae562a94f))
(.join 249856
(.leaf 18 0x30783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 18 0x30783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 430080
(.join 358400
(.join 321536
(.leaf 17 0x183c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 18 0x30984c26130984c26130984c26130984c260f0783))
(.join 393216
(.leaf 17 0x184c26130984c26130984c26130984c26130984)
(.leaf 18 0x30b84c26130984c26130984c26130984c26130984)))
(.join 501760
(.join 464896
(.leaf 17 0x185c2e170b85c2e170b85c2e170b85c2e170b85)
(.leaf 18 0x30d86c361b0d86c2e170b85c2e170b85c2e170b85))
(.join 538624
(.leaf 18 0x30d86c361b0d86c361b0d86c361b0d86c361b0d86)
(.leaf 18 0x30f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f86)))))
(.join 864256
(.join 718848
(.join 647168
(.join 610304
(.leaf 17 0x188c46231188c46231188c46231188c3e1f0f87)
(.leaf 18 0x31389c4e271389c4e271389c4e231188c46231188))
(.join 681984
(.leaf 17 0x18ac562b158ac562b158ac4e271389c4e271389)
(.leaf 18 0x3178bc5e2f178bc5e2f158ac562b158ac562b158a)))
(.join 790528
(.join 753664
(.leaf 17 0x18cc6633198cc662f178bc5e2f178bc5e2f178b)
(.leaf 18 0x31b8dc6e371b8cc6633198cc6633198cc6633198c))
(.join 827392
(.leaf 18 0x31d8ec76371b8dc6e371b8dc6e371b8dc6e371b8d)
(.leaf 18 0x31f8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e))))
(.join 1007616
(.join 935936
(.join 899072
(.leaf 17 0x18fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)
(.leaf 18 0x32190c86432190c86432190c86432190c863f1f8f))
(.join 970752
(.leaf 17 0x191c8e472391c8e472391c8e472190c86432190)
(.leaf 18 0x32592c964b2592c96472391c8e472391c8e472391)))
(.join 1079296
(.join 1042432
(.leaf 17 0x193c9e4b2592c964b2592c964b2592c964b2592)
(.leaf 18 0x32793c9e4f2793c9e4f2793c9e4f2793c9e4f2793))
(.join 1116160
(.leaf 18 0x32994ca6532994ca6532994ca6532994ca64f2793)
(.leaf 18 0x32b95cae572b95cae572b94ca6532994ca6532994))))))
(.join 1730560
(.join 1441792
(.join 1296384
(.join 1224704
(.join 1187840
(.leaf 17 0x196cae572b95cae572b95cae572b95cae572b95)
(.leaf 18 0x32d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96))
(.join 1259520
(.leaf 17 0x197cbe5f2f97cbe5f2f97cbe5f2d96cb65b2d96)
(.leaf 18 0x33198cc65f2f97cbe5f2f97cbe5f2f97cbe5f2f97)))
(.join 1368064
(.join 1331200
(.leaf 17 0x198cc6633198cc6633198cc6633198cc6633198)
(.leaf 18 0x33399cce673399cce673399cce673398cc6633198))
(.join 1404928
(.leaf 18 0x3359acd66b3399cce673399cce673399cce673399)
(.leaf 18 0x3359acd66b359acd66b359acd66b359acd66b359a))))
(.join 1585152
(.join 1513472
(.join 1476608
(.leaf 17 0x19bcde6f379bcde6f379bcde6f379acd66b359a)
(.leaf 18 0x3399bcde6f379bcde6f379bcde6f379bcde6f379b))
(.join 1548288
(.leaf 17 0x19cce673399cce673399cce673399cce673399c)
(.leaf 18 0x33b9dcee773b9dcee73399cce673399cce673399c)))
(.join 1656832
(.join 1619968
(.leaf 17 0x19dcee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 18 0x33d9ecf67b3d9ecf67b3d9ecf6773b9dcee773b9d))
(.join 1693696
(.leaf 18 0x33d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e)
(.leaf 18 0x33f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9e)))))
(.join 2019328
(.join 1873920
(.join 1802240
(.join 1765376
(.leaf 17 0x19fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f)
(.leaf 18 0x341a0d068341a0d068341a0d068341a0d068341a0))
(.join 1837056
(.leaf 17 0x1a1d068341a0d068341a0d068341a0d068341a0)
(.leaf 18 0x343a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)))
(.join 1945600
(.join 1908736
(.leaf 17 0x1a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)
(.leaf 18 0x345a2d168b45a2d168b45a2d168b45a2d168b45a2))
(.join 1982464
(.leaf 18 0x345a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 18 0x347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))))
(.join 2162688
(.join 2091008
(.join 2054144
(.leaf 17 0x1a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 18 0x349a4d269349a4d269349a4d269349a4d268f47a3))
(.join 2125824
(.leaf 17 0x1a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 18 0x34ba5d2e974ba5d2e974ba5d2e9349a4d269349a4)))
(.join 2234368
(.join 2197504
(.leaf 17 0x1a5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 18 0x34da6d369b4da6d2e974ba5d2e974ba5d2e974ba5))
(.join 2271232
(.leaf 18 0x34da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 18 0x34da6d369b4da6d369b4da6d369b4da6d369b4da6)))))))
(.join 3463168
(.join 2885632
(.join 2596864
(.join 2451456
(.join 2379776
(.join 2342912
(.leaf 17 0x1a7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 18 0x34fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7))
(.join 2414592
(.leaf 17 0x1a8d46a351a8d46a351a7d3e9f4fa7d3e9f4fa7)
(.leaf 18 0x351a8d46a351a8d46a351a8d46a351a8d46a351a8)))
(.join 2523136
(.join 2486272
(.leaf 17 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 18 0x353a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8))
(.join 2560000
(.leaf 18 0x353a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 18 0x355aad56ab55aad4ea753a9d4ea753a9d4ea753a9))))
(.join 2740224
(.join 2668544
(.join 2631680
(.leaf 17 0x1aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 18 0x355aad56ab55aad56ab55aad56ab55aad56ab55aa))
(.join 2703360
(.leaf 17 0x1abd5eaf57abd5eaf57abd5eab55aad56ab55aa)
(.leaf 18 0x357abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)))
(.join 2811904
(.join 2775040
(.leaf 17 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 18 0x359acd66b359acd66b359acd66b359abd5eaf57ab))
(.join 2848768
(.leaf 18 0x359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 18 0x359acd66b359acd66b359acd66b359acd66b359ac)))))
(.join 3174400
(.join 3028992
(.join 2957312
(.join 2920448
(.leaf 17 0x1add6eb75badd6eb75badd6eb75badd6eb359ac)
(.leaf 18 0x35badd6eb75badd6eb75badd6eb75badd6eb75bad))
(.join 2992128
(.leaf 17 0x1add6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 18 0x35daed76bb5daed76bb5daed76bb5daed6eb75bad)))
(.join 3100672
(.join 3063808
(.leaf 17 0x1aed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 18 0x35daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 3137536
(.leaf 18 0x35fafd7ebf5fafd7ebf5fafd7ebf5daed76bb5dae)
(.leaf 18 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))))
(.join 3317760
(.join 3246080
(.join 3209216
(.leaf 17 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 18 0x361b0d86c361b0d86c35fafd7ebf5fafd7ebf5faf))
(.join 3280896
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 18 0x361b0d86c361b0d86c361b0d86c361b0d86c361b0)))
(.join 3389440
(.join 3352576
(.leaf 17 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 18 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 3426304
(.leaf 18 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 18 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))))))
(.join 4040704
(.join 3751936
(.join 3606528
(.join 3534848
(.join 3497984
(.leaf 17 0x1b2d96cb65b2d96cb65b2d96c763b1d8ec763b1)
(.leaf 18 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 3569664
(.leaf 17 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 18 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)))
(.join 3678208
(.join 3641344
(.leaf 17 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 18 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 3715072
(.leaf 18 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 18 0x369b4da6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3))))
(.join 3895296
(.join 3823616
(.join 3786752
(.leaf 17 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 18 0x369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 3858432
(.leaf 17 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 18 0x369b4da6d369b4da6d369b4da6d369b4da6d369b4)))
(.join 3966976
(.join 3930112
(.leaf 17 0x1b5daed76bb5daed76bb4da6d369b4da6d369b4)
(.leaf 18 0x36bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 4003840
(.leaf 18 0x36bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 18 0x36bb5daed76bb5daed76bb5daed76bb5daed76bb5)))))
(.join 4329472
(.join 4184064
(.join 4112384
(.join 4075520
(.leaf 17 0x1b5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db5daed76bb5))
(.join 4147200
(.leaf 17 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6)))
(.join 4255744
(.join 4218880
(.leaf 17 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 4292608
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6))))
(.join 4472832
(.join 4401152
(.join 4364288
(.leaf 17 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 4435968
(.leaf 17 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6)))
(.join 4544512
(.join 4507648
(.leaf 17 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 4581376
(.leaf 18 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 18 0x36fb7db6db6db6db6df6db6db6db6db6db6db6db6))))))))
theorem cert28 : stopOK data28 cut28 = true := by decide +kernel
def cut29 : Tree := (.join 2603008
(.join 1300480
(.join 649216
(.join 323584
(.join 159744
(.join 77824
(.join 36864
(.leaf 19 0xc85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 20 0x3d1d4e26d35198c45f2d95ca850269248c421f8f07035))
(.join 118784
(.leaf 20 0x68b3592c4602f16eb3572a94ca14ea65289045a1d067e)
(.leaf 20 0x93c8e3f1a8b44a1d0982c05f8f87a3bdd6e771b79b4d6)))
(.join 241664
(.join 200704
(.leaf 20 0xbe5e2e96fb5d9ec75ead55aa54da4d16833c9c4d2612b)
(.leaf 20 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0582c160b0580))
(.join 282624
(.leaf 20 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 20 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 485376
(.join 403456
(.join 362496
(.leaf 19 0x60f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 20 0xc26130984c26130984c26130984c26130984c26130984))
(.join 444416
(.leaf 20 0xc26130984c26130984c26130984c26130984c26130984)
(.leaf 20 0xc2e170b85c2e170b84c26130984c26130984c26130984)))
(.join 567296
(.join 526336
(.leaf 20 0xc2e170b85c2e170b85c2e170b85c2e170b85c2e170b85)
(.leaf 20 0xc361b0d86c361b0d86c361b0d86c361b0b85c2e170b85))
(.join 608256
(.leaf 20 0xc3e1f0f87c3e1f0f87c361b0d86c361b0d86c361b0d86)
(.leaf 20 0xc46231188c461f0f87c3e1f0f87c3e1f0f87c3e1f0f87)))))
(.join 974848
(.join 811008
(.join 729088
(.join 688128
(.leaf 19 0x6271389c46231188c46231188c46231188c46231188)
(.leaf 20 0xc562b1389c4e271389c4e271389c4e271389c4e271389))
(.join 770048
(.leaf 20 0xc5e2f158ac562b158ac562b158ac562b158ac562b158a)
(.leaf 20 0xc662f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178b)))
(.join 892928
(.join 851968
(.leaf 20 0xc6633198cc6633198cc6633198cc6633198cc6633198c)
(.leaf 20 0xc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8d))
(.join 933888
(.leaf 20 0xc763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8d)
(.leaf 20 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3b1d8e))))
(.join 1136640
(.join 1054720
(.join 1013760
(.leaf 19 0x6432190c86432190c86432190c8643218fc7e3f1f8f)
(.leaf 20 0xc8e472391c8e472391c8e472390c86432190c86432190))
(.join 1095680
(.leaf 20 0xc964b2592c964b2591c8e472391c8e472391c8e472391)
(.leaf 20 0xc9e4f2792c964b2592c964b2592c964b2592c964b2592)))
(.join 1218560
(.join 1177600
(.leaf 20 0xc9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793)
(.leaf 20 0xca6532994ca6532994ca6532994ca6532994ca64f2793))
(.join 1259520
(.leaf 20 0xcae572b95cae572b95cae572b94ca6532994ca6532994)
(.leaf 20 0xcb65b2d96cae572b95cae572b95cae572b95cae572b95))))))
(.join 1951744
(.join 1626112
(.join 1462272
(.join 1380352
(.join 1339392
(.leaf 19 0x65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96)
(.leaf 20 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cb65b2d96))
(.join 1421312
(.leaf 20 0xcc6633198cc6633198cc65f2f97cbe5f2f97cbe5f2f97)
(.leaf 20 0xcce633198cc6633198cc6633198cc6633198cc6633198)))
(.join 1544192
(.join 1503232
(.leaf 20 0xcce673399cce673399cce673399cce673399cce673399)
(.leaf 20 0xcd66b359acd66b359acd66b359acce673399cce673399))
(.join 1585152
(.leaf 20 0xcde6f379acd66b359acd66b359acd66b359acd66b359a)
(.leaf 20 0xcde6f379bcde6f379bcde6f379bcde6f379bcde6f379b))))
(.join 1787904
(.join 1705984
(.join 1665024
(.leaf 19 0x673399cce673399cce673399bcde6f379bcde6f379b)
(.leaf 20 0xce673399cce673399cce673399cce673399cce673399c))
(.join 1746944
(.leaf 20 0xcee773b9dcee773b9dcee773b9dcee773b9dcee77399c)
(.leaf 20 0xcf67b3d9ecf6773b9dcee773b9dcee773b9dcee773b9d)))
(.join 1869824
(.join 1828864
(.leaf 20 0xcf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e)
(.leaf 20 0xcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9ecf67b3d9e))
(.join 1910784
(.leaf 20 0xcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f)
(.leaf 20 0xd068341a0d068341a0d068341a0d0683419fcfe7f3f9f)))))
(.join 2277376
(.join 2113536
(.join 2031616
(.join 1990656
(.leaf 19 0x68341a0d068341a0d068341a0d068341a0d068341a0)
(.leaf 20 0xd0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8341a0))
(.join 2072576
(.leaf 20 0xd0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)
(.leaf 20 0xd168b45a2d168b45a2d168b45a2d168b45a2d168b43a1)))
(.join 2195456
(.join 2154496
(.leaf 20 0xd168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 20 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f45a2))
(.join 2236416
(.leaf 20 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 20 0xd269349a4d269349a4d269349a4d269349a4d268f47a3))))
(.join 2439168
(.join 2357248
(.join 2316288
(.leaf 19 0x69349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 20 0xd2e974ba5d2e974ba5d2e974ba5d2e9749a4d269349a4))
(.join 2398208
(.leaf 20 0xd2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 20 0xd369b4da6d369b4da6d36974ba5d2e974ba5d2e974ba5)))
(.join 2521088
(.join 2480128
(.leaf 20 0xd369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 20 0xd3e9f4fa7d369b4da6d369b4da6d369b4da6d369b4da6))
(.join 2562048
(.leaf 20 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 20 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)))))))
(.join 3905536
(.join 3254272
(.join 2928640
(.join 2764800
(.join 2682880
(.join 2641920
(.leaf 19 0x6a351a8d46a351a8d46a351a8d46a351a8d3e9f4fa7)
(.leaf 20 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))
(.join 2723840
(.leaf 20 0xd4ea753a9d4ea751a8d46a351a8d46a351a8d46a351a8)
(.leaf 20 0xd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)))
(.join 2846720
(.join 2805760
(.leaf 20 0xd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 20 0xd56ab55aad56ab55aad56ab55aad56ab55aad4ea753a9))
(.join 2887680
(.leaf 20 0xd56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 20 0xd5eaf57aad56ab55aad56ab55aad56ab55aad56ab55aa))))
(.join 3090432
(.join 3008512
(.join 2967552
(.leaf 19 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 20 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))
(.join 3049472
(.leaf 20 0xd66b359acd66b359acd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 20 0xd66b359acd66b359acd66b359acd66b359acd66b359ac)))
(.join 3172352
(.join 3131392
(.leaf 20 0xd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 20 0xd6eb75badd6eb75badd6eb75bacd66b359acd66b359ac))
(.join 3213312
(.leaf 20 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 20 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)))))
(.join 3579904
(.join 3416064
(.join 3334144
(.join 3293184
(.leaf 19 0x6bb5daed76bb5daed76bb5daed76b75badd6eb75bad)
(.leaf 20 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 3375104
(.leaf 20 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 20 0xd7ebf5fafd7ebf5fafd7ebf5fafd76bb5daed76bb5dae)))
(.join 3497984
(.join 3457024
(.leaf 20 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 20 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 3538944
(.leaf 20 0xd86c361b0d86c361b0d86bf5fafd7ebf5fafd7ebf5faf)
(.leaf 20 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0))))
(.join 3741696
(.join 3659776
(.join 3618816
(.leaf 19 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 20 0xd8ec763b1d86c361b0d86c361b0d86c361b0d86c361b0))
(.join 3700736
(.leaf 20 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 20 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)))
(.join 3823616
(.join 3782656
(.leaf 20 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 20 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c763b1))
(.join 3864576
(.leaf 20 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 20 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))))))
(.join 4556800
(.join 4231168
(.join 4067328
(.join 3985408
(.join 3944448
(.leaf 19 0x6cf67b3d9ecf67b3d96cb65b2d96cb65b2d96cb65b2)
(.leaf 20 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 4026368
(.leaf 20 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 20 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)))
(.join 4149248
(.join 4108288
(.leaf 20 0xda6d369b4da6d369b4da6d369b4da6d369b3d9ecf67b3)
(.leaf 20 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 4190208
(.leaf 20 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 20 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))))
(.join 4392960
(.join 4311040
(.join 4270080
(.leaf 19 0x6d76bb5daed76bb5daed76bb5daed76bb5daed369b4)
(.leaf 20 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 4352000
(.leaf 20 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 20 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)))
(.join 4474880
(.join 4433920
(.leaf 20 0xdb6db6db6daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 20 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 4515840
(.leaf 20 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 20 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)))))
(.join 4882432
(.join 4718592
(.join 4636672
(.join 4595712
(.leaf 19 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 20 0xdbedf6fb7dbedf6fb7db6db6db6db6db6db6db6db6db6))
(.join 4677632
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)))
(.join 4800512
(.join 4759552
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 4841472
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))))
(.join 5044224
(.join 4962304
(.join 4921344
(.leaf 19 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 5003264
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)))
(.join 5126144
(.join 5085184
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 5167104
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 20 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))))))))
theorem cert29 : stopOK data29 cut29 = true := by decide +kernel
def cut30 : Tree := (.join 2930688
(.join 1464320
(.join 731136
(.join 364544
(.join 180224
(.join 88064
(.join 43008
(.leaf 22 0x78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 22 0x11c8a42a04f8783a9c4da6a33188be5b2b950a04d24918843f))
(.join 133120
(.leaf 22 0x1dce972b85b8d86a33d96c7612f974b558ab550a44fa6d2e92)
(.leaf 23 0x5429947a1cfe7736994ba552590c763114884320f037fbe9ecf2)))
(.join 272384
(.join 225280
(.leaf 22 0x30581c0e070381c06030180c05faf576b95b6d365b0d76b154)
(.leaf 23 0x60f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c160b0582))
(.join 317440
(.leaf 22 0x30783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 23 0x60f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 546816
(.join 454656
(.join 409600
(.leaf 22 0x30984c260f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 22 0x30984c26130984c26130984c26130984c26130984c26130984))
(.join 499712
(.leaf 22 0x30984c26130984c26130984c26130984c26130984c26130984)
(.leaf 23 0x6170b85c2e170b85c2e170b85c2e170984c26130984c26130984)))
(.join 638976
(.join 591872
(.leaf 22 0x30b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85)
(.leaf 23 0x61b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86))
(.join 684032
(.leaf 22 0x30f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f86c361b0d86)
(.leaf 23 0x6231188c46231188c46231188c46231188c461f0f87c3e1f0f87)))))
(.join 1097728
(.join 913408
(.join 821248
(.join 776192
(.leaf 22 0x31389c4e271389c4e271389c4e271389c4e231188c46231188)
(.leaf 22 0x3158ac562b158ac562b158ac562b158ac4e271389c4e271389))
(.join 866304
(.leaf 22 0x3178bc5e2f178bc5e2f178bc5e2f178bc562b158ac562b158a)
(.leaf 23 0x633198cc6633198cc6633198cc6633198cc5e2f178bc5e2f178b)))
(.join 1005568
(.join 958464
(.leaf 22 0x31b8dc6e371b8dc6e371b8dc6e371b8dc6633198cc6633198c)
(.leaf 23 0x63b1d8ec763b1d8ec763b1d8ec763b1d8dc6e371b8dc6e371b8d))
(.join 1050624
(.leaf 22 0x31f8fc7e3f1f8fc7e3f1f8fc7e3f1d8ec763b1d8ec763b1d8e)
(.leaf 23 0x6432190c86432190c86432190c7e3f1f8fc7e3f1f8fc7e3f1f8f))))
(.join 1280000
(.join 1187840
(.join 1142784
(.leaf 22 0x32391c8e472391c8e472190c86432190c86432190c86432190)
(.leaf 22 0x32592c964b2591c8e472391c8e472391c8e472391c8e472391))
(.join 1232896
(.leaf 22 0x32592c964b2592c964b2592c964b2592c964b2592c964b2592)
(.leaf 23 0x64f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793)))
(.join 1372160
(.join 1325056
(.leaf 22 0x32994ca6532994ca6532994ca6532994ca6532994c9e4f2793)
(.leaf 23 0x6572b95cae572b95cae572b95cae572994ca6532994ca6532994))
(.join 1417216
(.leaf 22 0x32d96cb65b2d96cae572b95cae572b95cae572b95cae572b95)
(.leaf 23 0x65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96))))))
(.join 2197504
(.join 1830912
(.join 1646592
(.join 1554432
(.join 1509376
(.leaf 22 0x32f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)
(.leaf 22 0x33198cc6633198cc6633198cc6633198cbe5f2f97cbe5f2f97))
(.join 1599488
(.leaf 22 0x33399cce673399cc6633198cc6633198cc6633198cc6633198)
(.leaf 23 0x6673399cce673399cce673399cce673399cce673399cce673399)))
(.join 1738752
(.join 1691648
(.leaf 22 0x3359acd66b359acd66b359acd66b359acd66b359acd66b3399)
(.leaf 23 0x66f379bcde6f379bcde6f379acd66b359acd66b359acd66b359a))
(.join 1783808
(.leaf 22 0x3379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379b)
(.leaf 23 0x673399cce673399cce673399cce673399cce673399cce673379b))))
(.join 2013184
(.join 1921024
(.join 1875968
(.leaf 22 0x33b9dcee773b9dcee77399cce673399cce673399cce673399c)
(.leaf 22 0x33b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d))
(.join 1966080
(.leaf 22 0x33d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3b9dcee773b9d)
(.leaf 23 0x67f3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e)))
(.join 2105344
(.join 2058240
(.leaf 22 0x33f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f)
(.leaf 23 0x68341a0d068341a0cfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f))
(.join 2150400
(.leaf 22 0x341a0d068341a0d068341a0d068341a0d068341a0d068341a0)
(.leaf 23 0x68743a1d0e8743a1d0e8743a1d0e8341a0d068341a0d068341a0)))))
(.join 2564096
(.join 2379776
(.join 2287616
(.join 2242560
(.leaf 22 0x343a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)
(.leaf 22 0x345a2d168b45a2d168b45a2d168b45a2d0e8743a1d0e8743a1))
(.join 2332672
(.leaf 22 0x345a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 23 0x68f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8b45a2d168b45a2)))
(.join 2471936
(.join 2424832
(.leaf 22 0x347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 23 0x69349a4d269349a4d269349a4d269349a4d268f47a3d1e8f47a3))
(.join 2516992
(.leaf 22 0x349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 23 0x6974ba5d2e974ba5d2e974ba5d2e974ba4d269349a4d269349a4))))
(.join 2746368
(.join 2654208
(.join 2609152
(.leaf 22 0x34ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 22 0x34da6d369b4da6d369b4da6d2e974ba5d2e974ba5d2e974ba5))
(.join 2699264
(.leaf 22 0x34da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 23 0x69f4fa7d3e9f4da6d369b4da6d369b4da6d369b4da6d369b4da6)))
(.join 2838528
(.join 2791424
(.leaf 22 0x34fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 23 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7))
(.join 2883584
(.leaf 22 0x351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a7)
(.leaf 23 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)))))))
(.join 4397056
(.join 3663872
(.join 3297280
(.join 3112960
(.join 3020800
(.join 2975744
(.leaf 22 0x353a9d4ea753a9d4ea753a9d4ea751a8d46a351a8d46a351a8)
(.leaf 22 0x353a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))
(.join 3065856
(.leaf 22 0x355a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 23 0x6ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)))
(.join 3205120
(.join 3158016
(.leaf 22 0x355aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 23 0x6af57abd5eaf57abd5eaf57abd56ab55aad56ab55aad56ab55aa))
(.join 3250176
(.leaf 22 0x357abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 23 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))))
(.join 3479552
(.join 3387392
(.join 3342336
(.leaf 22 0x359acd66b359acd66b359acd66b359acd66b359acd66af57ab)
(.leaf 22 0x359acd66b359acd66b359acd66b359acd66b359acd66b359ac))
(.join 3432448
(.leaf 22 0x35badd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 23 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)))
(.join 3571712
(.join 3524608
(.leaf 22 0x35badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 23 0x6bb5daed76bb5dadd6eb75badd6eb75badd6eb75badd6eb75bad))
(.join 3616768
(.leaf 22 0x35daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 23 0x6bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)))))
(.join 4030464
(.join 3846144
(.join 3753984
(.join 3708928
(.leaf 22 0x35fafd7ebf5fafd7ebb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 22 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 3799040
(.leaf 22 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 23 0x6c361b0d86c361afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)))
(.join 3938304
(.join 3891200
(.leaf 22 0x361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 23 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0))
(.join 3983360
(.leaf 22 0x363b1d8ec361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 23 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))))
(.join 4212736
(.join 4120576
(.join 4075520
(.leaf 22 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 22 0x363b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 4165632
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c763b1)
(.leaf 23 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)))
(.join 4304896
(.join 4257792
(.leaf 22 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 23 0x6cf67b3d9ecf67b3d9ecf67b3d96cb65b2d96cb65b2d96cb65b2))
(.join 4349952
(.leaf 22 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 23 0x6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))))))
(.join 5130240
(.join 4763648
(.join 4579328
(.join 4487168
(.join 4442112
(.leaf 22 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 22 0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 4532224
(.leaf 22 0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 23 0x6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)))
(.join 4671488
(.join 4624384
(.leaf 22 0x36bb5daed76bb5daed769b4da6d369b4da6d369b4da6d369b4)
(.leaf 23 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 4716544
(.leaf 22 0x36bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 23 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))))
(.join 4945920
(.join 4853760
(.join 4808704
(.leaf 22 0x36db6db6db6db6db6db6db5daed76bb5daed76bb5daed76bb5)
(.leaf 22 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 4898816
(.leaf 22 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 23 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)))
(.join 5038080
(.join 4990976
(.leaf 22 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 23 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6db6db6db6db6))
(.join 5083136
(.leaf 22 0x36fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 23 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)))))
(.join 5496832
(.join 5312512
(.join 5220352
(.join 5175296
(.leaf 22 0x36fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 22 0x36fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 5265408
(.leaf 22 0x371b8dc6e371b8dc6e371b8dbee371b8dc6df6fb7dbee371b7)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)))
(.join 5404672
(.join 5357568
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 5449728
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))))
(.join 5679104
(.join 5586944
(.join 5541888
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 5632000
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)))
(.join 5771264
(.join 5724160
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 5816320
(.leaf 22 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 23 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))))))))
theorem cert30 : stopOK data30 cut30 = true := by decide +kernel
def cut31 : Tree := (.join 3299328
(.join 1648640
(.join 823296
(.join 409600
(.join 202752
(.join 100352
(.join 49152
(.leaf 25 0x46210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 25 0xa651279329548a311083401f0f075389b4d4663117cb6572a1409a49))
(.join 151552
(.leaf 25 0x1128742a0d017ebe5e8f07639dc6df6db59a4ce64b1582bc5c2d15eab)
(.leaf 25 0x17cbc5d2e16cb3d8ebf5bab54a9d4aa2d067b399a4c2592891c7e3717)))
(.join 305152
(.join 253952
(.leaf 25 0x182c160b0582c0e070381c0e070180c0603017fbfdfeff7fbf5fafd7e)
(.leaf 25 0x183c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))
(.join 356352
(.leaf 25 0x183c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 26 0x30783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 616448
(.join 512000
(.join 460800
(.leaf 25 0x184c26130984c26130983c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 25 0x184c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 563200
(.leaf 25 0x184c26130984c26130984c26130984c26130984c26130984c26130984)
(.leaf 26 0x30b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c26130984)))
(.join 718848
(.join 667648
(.leaf 25 0x186c361b0d86c361b0d86c2e170b85c2e170b85c2e170b85c2e170b85)
(.leaf 25 0x187c3e1f0f86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86))
(.join 770048
(.leaf 25 0x188c46230f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87)
(.leaf 26 0x31389c4e271188c46231188c46231188c46231188c46231188c46231188)))))
(.join 1234944
(.join 1028096
(.join 925696
(.join 874496
(.leaf 25 0x18ac562b158ac4e271389c4e271389c4e271389c4e271389c4e271389)
(.leaf 25 0x18bc5e2f178bc5e2b158ac562b158ac562b158ac562b158ac562b158a))
(.join 976896
(.leaf 25 0x18cc6633198cc6633178bc5e2f178bc5e2f178bc5e2f178bc5e2f178b)
(.leaf 25 0x18dc6e371b8dc6e371b8cc6633198cc6633198cc6633198cc6633198c)))
(.join 1130496
(.join 1079296
(.leaf 25 0x18ec763b1d8ec763b1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8d)
(.leaf 25 0x18fc7e3f1f8fc7e3f1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e))
(.join 1181696
(.leaf 25 0x190c86432190c863f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)
(.leaf 26 0x32391c8e472390c86432190c86432190c86432190c86432190c86432190))))
(.join 1441792
(.join 1337344
(.join 1286144
(.leaf 25 0x192c96472391c8e472391c8e472391c8e472391c8e472391c8e472391)
(.leaf 25 0x192c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592))
(.join 1388544
(.leaf 25 0x193c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2592)
(.leaf 26 0x32994ca6532994ca6532994ca6532994ca6532994ca6532793c9e4f2793)))
(.join 1544192
(.join 1492992
(.leaf 25 0x195cae572b95cae572b95cae572b95cae532994ca6532994ca6532994)
(.leaf 25 0x196cb65b2d96cb65b2d95cae572b95cae572b95cae572b95cae572b95))
(.join 1595392
(.leaf 25 0x197cbe5b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96)
(.leaf 26 0x32f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97))))))
(.join 2473984
(.join 2060288
(.join 1853440
(.join 1751040
(.join 1699840
(.leaf 25 0x198cc6633198cc6633198cc6633198cc6633198cc6633198cbe5f2f97)
(.leaf 25 0x199cce673399cce673399cce673399cc6633198cc6633198cc6633198))
(.join 1802240
(.leaf 25 0x19acd66b3599cce673399cce673399cce673399cce673399cce673399)
(.leaf 25 0x19acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a)))
(.join 1955840
(.join 1904640
(.leaf 25 0x19bcde6f379bcde6f379bcde6f379bcde6f379bcde6f359acd66b359a)
(.leaf 25 0x19cce673399cce673379bcde6f379bcde6f379bcde6f379bcde6f379b))
(.join 2007040
(.leaf 25 0x19cce673399cce673399cce673399cce673399cce673399cce673399c)
(.leaf 26 0x33b9dcee773b9dcee773b9dcee773b9dcee773b9dcee77399cce673399c))))
(.join 2267136
(.join 2162688
(.join 2111488
(.leaf 25 0x19ecf67b3d9ecf6773b9dcee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 25 0x19ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e))
(.join 2213888
(.leaf 25 0x19fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9ecf67b3d9e)
(.leaf 26 0x33f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f)))
(.join 2369536
(.join 2318336
(.leaf 25 0x1a0d068341a0d068341a0d068341a0d068341a0d068341a0d06833f9f)
(.leaf 25 0x1a1d0e8743a0d068341a0d068341a0d068341a0d068341a0d068341a0))
(.join 2420736
(.leaf 25 0x1a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)
(.leaf 26 0x345a2d168b45a2d168b45a2d0e8743a1d0e8743a1d0e8743a1d0e8743a1)))))
(.join 2885632
(.join 2678784
(.join 2576384
(.join 2525184
(.leaf 25 0x1a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 25 0x1a3d1e8f47a3d1e8f47a3d1e8f47a2d168b45a2d168b45a2d168b45a2))
(.join 2627584
(.leaf 25 0x1a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 25 0x1a4d269349a4d269349a4d269349a4d268f47a3d1e8f47a3d1e8f47a3)))
(.join 2781184
(.join 2729984
(.leaf 25 0x1a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 25 0x1a5d2e974ba5d2e974ba5d2e974ba5d269349a4d269349a4d269349a4))
(.join 2832384
(.leaf 25 0x1a5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 26 0x34da6d369b4da6d369b4da6d36974ba5d2e974ba5d2e974ba5d2e974ba5))))
(.join 3092480
(.join 2988032
(.join 2936832
(.leaf 25 0x1a6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 25 0x1a7d3e9f4fa7d3e9f4da6d369b4da6d369b4da6d369b4da6d369b4da6))
(.join 3039232
(.leaf 25 0x1a7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 26 0x351a8d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)))
(.join 3194880
(.join 3143680
(.leaf 25 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 25 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))
(.join 3246080
(.leaf 25 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8d46a351a8)
(.leaf 26 0x353a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)))))))
(.join 4950016
(.join 4124672
(.join 3710976
(.join 3504128
(.join 3401728
(.join 3350528
(.leaf 25 0x1aad56ab55aad56ab55aad4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 25 0x1aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa))
(.join 3452928
(.leaf 25 0x1aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 25 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eab55aa)))
(.join 3606528
(.join 3555328
(.leaf 25 0x1abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 25 0x1acd66b359acd66b357abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))
(.join 3657728
(.leaf 25 0x1acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 26 0x359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac))))
(.join 3917824
(.join 3813376
(.join 3762176
(.leaf 25 0x1add6eb75badd6eb75badd6eb75badd6eb75bacd66b359acd66b359ac)
(.leaf 25 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad))
(.join 3864576
(.leaf 25 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 26 0x35daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76b75bad)))
(.join 4020224
(.join 3969024
(.leaf 25 0x1aed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 25 0x1afd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 4071424
(.leaf 25 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 26 0x35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)))))
(.join 4536320
(.join 4329472
(.join 4227072
(.join 4175872
(.leaf 25 0x1b0d86c35fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 25 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0))
(.join 4278272
(.leaf 25 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 25 0x1b1d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)))
(.join 4431872
(.join 4380672
(.leaf 25 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 25 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 4483072
(.leaf 25 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 26 0x365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c763b1))))
(.join 4743168
(.join 4638720
(.join 4587520
(.leaf 25 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 25 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 4689920
(.leaf 25 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf65b2d96cb65b2d96cb65b2)
(.leaf 26 0x367b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)))
(.join 4845568
(.join 4794368
(.leaf 25 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 25 0x1b4da6d369b4da6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 4896768
(.leaf 25 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 26 0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))))))
(.join 5775360
(.join 5361664
(.join 5154816
(.join 5052416
(.join 5001216
(.leaf 25 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 25 0x1b5daed76bb5daed76bb5daed76bb5daed76bb5daed769b4da6d369b4))
(.join 5103616
(.leaf 25 0x1b5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 25 0x1b5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)))
(.join 5257216
(.join 5206016
(.leaf 25 0x1b6db6db6bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 25 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 5308416
(.leaf 25 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 26 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6))))
(.join 5568512
(.join 5464064
(.join 5412864
(.leaf 25 0x1b7db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 25 0x1b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 5515264
(.leaf 25 0x1b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 26 0x36fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)))
(.join 5670912
(.join 5619712
(.leaf 25 0x1b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 25 0x1b8dc6e371b8dc6e371b8dc6e36fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 5722112
(.leaf 25 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 26 0x371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)))))
(.join 6187008
(.join 5980160
(.join 5877760
(.join 5826560
(.leaf 25 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 25 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 5928960
(.leaf 25 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dc6e371b9dcee371b8dc6e371b8)))
(.join 6082560
(.join 6031360
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))
(.join 6133760
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 26 0x373b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))))
(.join 6393856
(.join 6289408
(.join 6238208
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))
(.join 6340608
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 26 0x373b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)))
(.join 6496256
(.join 6445056
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))
(.join 6547456
(.leaf 25 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 26 0x373b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))))))))
theorem cert31 : stopOK data31 cut31 = true := by decide +kernel
def cut32 : Tree := (.join 3717120
(.join 1857536
(.join 927744
(.join 462848
(.join 229376
(.join 112640
(.join 55296
(.leaf 28 0x281349246210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 28 0x5fae96cb256aa54aa04e261268f45a1d06803e1e0ea71369a8cc622f96cae54))
(.join 169984
(.leaf 28 0x9bcce5d2a9348a3b198ac461908823fdf6f779bb9d4e670b75b2d4683318ec3)
(.leaf 29 0x17ebf5fafd7dbedf6fb7dbe5f2f97cbdddae56eb5596c35dacd56a14ca45127f3b)))
(.join 346112
(.join 286720
(.leaf 28 0xc1e0f0783c1e0b0582c160b0381c0e070381c06030180c0602ff7fbfdfeff7e)
(.leaf 29 0x183c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))
(.join 403456
(.leaf 28 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 29 0x183c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 694272
(.join 577536
(.join 520192
(.leaf 28 0xc26130984c26130984c26130984c26130783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 28 0xc26130984c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 634880
(.leaf 28 0xc2e170b85c26130984c26130984c26130984c26130984c26130984c26130984)
(.leaf 29 0x185c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85)))
(.join 811008
(.join 751616
(.leaf 28 0xc361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c2e170b85c2e170b85)
(.leaf 29 0x187c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c361b0d86c361b0d86c361b0d86))
(.join 868352
(.leaf 28 0xc46231188c46231188c46231188c46231188c3e1f0f87c3e1f0f87c3e1f0f87)
(.leaf 29 0x189c4e271389c4e271389c4e271389c4e271389c4e271188c46231188c46231188)))))
(.join 1392640
(.join 1159168
(.join 1042432
(.join 985088
(.leaf 28 0xc562b158ac562b158ac562b158ac562b158ac562b158ac56271389c4e271389)
(.leaf 28 0xc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178ac562b158a))
(.join 1099776
(.leaf 28 0xc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc662f178b)
(.leaf 29 0x18dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e37198c)))
(.join 1275904
(.join 1216512
(.leaf 28 0xc7e3b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e)
(.leaf 29 0x190c863f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f))
(.join 1333248
(.leaf 28 0xc86432190c86432190c86432190c86432190c86432190c86432190c86432190)
(.leaf 29 0x191c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391))))
(.join 1624064
(.join 1507328
(.join 1449984
(.leaf 28 0xc964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2591)
(.leaf 28 0xc9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c964b2592))
(.join 1564672
(.leaf 28 0xca6532994ca6532994ca6532994ca6532994ca6532994c9e4f2793c9e4f2793)
(.leaf 29 0x195cae572b95cae572b95cae572b95cae572b94ca6532994ca6532994ca6532994)))
(.join 1740800
(.join 1681408
(.leaf 28 0xcb65b2d96cb65b2d96cb65b2d95cae572b95cae572b95cae572b95cae572b95)
(.leaf 29 0x197cbe5f2f97cbe5b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96))
(.join 1798144
(.leaf 28 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)
(.leaf 29 0x198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198))))))
(.join 2787328
(.join 2322432
(.join 2088960
(.join 1972224
(.join 1914880
(.leaf 28 0xcce673399cce673399cce673399cce673399cce673399cce633198cc6633198)
(.leaf 28 0xcd66b359acd66b359acd66b359acce673399cce673399cce673399cce673399))
(.join 2029568
(.leaf 28 0xcde6f359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a)
(.leaf 29 0x19bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379b)))
(.join 2205696
(.join 2146304
(.leaf 28 0xce673399cce673399cce673399cce673399cce673399bcde6f379bcde6f379b)
(.leaf 29 0x19dcee773b9dcee73399cce673399cce673399cce673399cce673399cce673399c))
(.join 2263040
(.leaf 28 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 29 0x19ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9dcee773b9dcee773b9d))))
(.join 2553856
(.join 2437120
(.join 2379776
(.leaf 28 0xcfe7f3f9fcf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e)
(.leaf 28 0xcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f))
(.join 2494464
(.leaf 28 0xd068341a0d068341a0d068341a0d06833f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f)
(.leaf 29 0x1a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0)))
(.join 2670592
(.join 2611200
(.leaf 28 0xd0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a0d068341a0)
(.leaf 29 0x1a2d168743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1))
(.join 2727936
(.leaf 28 0xd168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 29 0x1a3d1e8f47a3d1e8f47a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)))))
(.join 3252224
(.join 3018752
(.join 2902016
(.join 2844672
(.leaf 28 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 28 0xd269349a4d269349a4d269349a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3))
(.join 2959360
(.leaf 28 0xd269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 29 0x1a5d2e974ba5d2e974ba5d2e974ba4d269349a4d269349a4d269349a4d269349a4)))
(.join 3135488
(.join 3076096
(.leaf 28 0xd2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 29 0x1a6d369b4da6d369b4da6d369b4da5d2e974ba5d2e974ba5d2e974ba5d2e974ba5))
(.join 3192832
(.leaf 28 0xd369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 29 0x1a7d3e9f4fa7d3e9f4fa7d3e9b4da6d369b4da6d369b4da6d369b4da6d369b4da6))))
(.join 3483648
(.join 3366912
(.join 3309568
(.leaf 28 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 28 0xd46a351a8d469f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7))
(.join 3424256
(.leaf 28 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 29 0x1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)))
(.join 3600384
(.join 3540992
(.leaf 28 0xd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea751a8)
(.leaf 29 0x1a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))
(.join 3657728
(.leaf 28 0xd56ab55aad56ab55aad56ab55aad56ab55aad56ab53a9d4ea753a9d4ea753a9)
(.leaf 29 0x1aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)))))))
(.join 5576704
(.join 4646912
(.join 4182016
(.join 3948544
(.join 3831808
(.join 3774464
(.leaf 28 0xd5eaf57abd5eaf57aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 28 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))
(.join 3889152
(.leaf 28 0xd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 29 0x1acd66b359acd66b359acd66b359acd66b359acd66b359acd5eaf57abd5eaf57ab)))
(.join 4065280
(.join 4005888
(.leaf 28 0xd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 29 0x1add6eb75badd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac))
(.join 4122624
(.leaf 28 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 29 0x1add6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad))))
(.join 4413440
(.join 4296704
(.join 4239360
(.leaf 28 0xd76bb5daed76bb5daed76bb5daed76bb5dadd6eb75badd6eb75badd6eb75bad)
(.leaf 28 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 4354048
(.leaf 28 0xd76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 29 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebb5daed76bb5dae)))
(.join 4530176
(.join 4470784
(.leaf 28 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 29 0x1afd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf))
(.join 4587520
(.leaf 28 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c35faf)
(.leaf 29 0x1b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)))))
(.join 5111808
(.join 4878336
(.join 4761600
(.join 4704256
(.leaf 28 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 28 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b0))
(.join 4818944
(.leaf 28 0xd8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 29 0x1b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)))
(.join 4995072
(.join 4935680
(.leaf 28 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c763b1)
(.leaf 29 0x1b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 5052416
(.leaf 28 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 29 0x1b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecb65b2d96cb65b2))))
(.join 5343232
(.join 5226496
(.join 5169152
(.leaf 28 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 28 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 5283840
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 29 0x1b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)))
(.join 5459968
(.join 5400576
(.leaf 28 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 29 0x1b5daed369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4))
(.join 5517312
(.leaf 28 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 29 0x1b5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))))))
(.join 6506496
(.join 6041600
(.join 5808128
(.join 5691392
(.join 5634048
(.leaf 28 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 28 0xdb6db6db6db6db6db6db6db6db6db6db6db6daed76bb5daed76bb5daed76bb5))
(.join 5748736
(.leaf 28 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 29 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)))
(.join 5924864
(.join 5865472
(.leaf 28 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 29 0x1b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6db6))
(.join 5982208
(.leaf 28 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 29 0x1b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))))
(.join 6273024
(.join 6156288
(.join 6098944
(.leaf 28 0xdbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 28 0xdc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b7dbedf6fb7))
(.join 6213632
(.leaf 28 0xdc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 29 0x1b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)))
(.join 6389760
(.join 6330368
(.leaf 28 0xdc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 29 0x1b9dcee773b9dcee371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 6447104
(.leaf 28 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 29 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)))))
(.join 6971392
(.join 6737920
(.join 6621184
(.join 6563840
(.leaf 28 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 28 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))
(.join 6678528
(.leaf 28 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 29 0x1b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)))
(.join 6854656
(.join 6795264
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badcee775badd6eb73b9dcee775b9dcee773b9)
(.leaf 29 0x1badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))
(.join 6912000
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 29 0x1badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))))
(.join 7202816
(.join 7086080
(.join 7028736
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))
(.join 7143424
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 29 0x1badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)))
(.join 7319552
(.join 7260160
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 29 0x1badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))
(.join 7376896
(.leaf 28 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 29 0x1badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))))))))
theorem cert32 : stopOK data32 cut32 = true := by decide +kernel
def cut33 : Tree := (.join 4093952
(.join 2045952
(.join 1021952
(.join 509952
(.join 253952
(.join 124928
(.join 61440
(.leaf 31 0x16cae54281349246210fc78381a8c85c2b1409444200e86830160a04c1c0d32180b858)
(.leaf 31 0x35da6ce6531982bd5cad160ac53a8d3e9a4b2491e8b43a0d007c3c1d4e26d35198c45f))
(.join 188416
(.leaf 31 0x56eaf53a752a8d429ece66b3196ca249208dc5e270f8541a04fe7cbd5e2ec74391c0db)
(.leaf 32 0xbfdfafd7ebf5fafb7dbedf6fb7cbe5f2f97cbe5eef77bbddeef57abd5e6e970b65a2c95f)))
(.join 380928
(.join 317440
(.leaf 31 0x60f0783c1e0f0783c160b0582c160b0581c0e070381c0e030180c0603017fbfdfeff7f)
(.leaf 31 0x60f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))
(.join 444416
(.leaf 31 0x60f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 32 0xc1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783))))
(.join 765952
(.join 636928
(.join 573440
(.leaf 31 0x6130984c26130984c26130984c26130984c1e0f0783c1e0f0783c1e0f0783c1e0f0783)
(.leaf 31 0x6130984c26130984c26130984c26130984c26130984c26130984c26130984c26130984))
(.join 700416
(.leaf 31 0x6170b85c2e170984c26130984c26130984c26130984c26130984c26130984c26130984)
(.leaf 32 0xc2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85)))
(.join 892928
(.join 829440
(.leaf 31 0x61b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0b85c2e170b85)
(.leaf 31 0x61f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0d86c361b0d86c361b0d86))
(.join 956416
(.leaf 31 0x6231188c46231188c46231188c46231188c46231188c46231187c3e1f0f87c3e1f0f87)
(.leaf 32 0xc4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e231188c46231188)))))
(.join 1533952
(.join 1277952
(.join 1148928
(.join 1085440
(.leaf 31 0x62b158ac562b158ac562b158ac562b158ac562b158ac562b158ac562b158ac56271389)
(.leaf 31 0x633198cc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178b))
(.join 1212416
(.leaf 31 0x6371b8dc6e37198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198c)
(.leaf 32 0xc763b1d8ec763b1d8ec6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8d)))
(.join 1404928
(.join 1341440
(.leaf 31 0x63f1f8fc7e3f1f8fc7e3f1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e)
(.leaf 31 0x6432190c86432190c8643218fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f))
(.join 1468416
(.leaf 31 0x6472391c8e472391c8e472190c86432190c86432190c86432190c86432190c86432190)
(.leaf 32 0xc964b2592c964b2592c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391))))
(.join 1789952
(.join 1660928
(.join 1597440
(.leaf 31 0x64f2793c9e4f2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592)
(.leaf 31 0x6532993c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793))
(.join 1724416
(.leaf 31 0x6532994ca6532994ca6532994ca6532994ca6532994ca6532994ca6532994ca6532994)
(.leaf 32 0xcae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae532994)))
(.join 1916928
(.join 1853440
(.leaf 31 0x65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2b95cae572b95)
(.leaf 31 0x65f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5b2d96cb65b2d96cb65b2d96))
(.join 1980416
(.leaf 31 0x6633198cc6633198cc6633198cc6632f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)
(.leaf 32 0xcce673399cce673198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198))))))
(.join 3069952
(.join 2557952
(.join 2301952
(.join 2172928
(.join 2109440
(.leaf 31 0x6673399cce673399cce673399cce673399cce673399cce673399cce673399cce673399)
(.leaf 31 0x66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd6673399))
(.join 2236416
(.leaf 31 0x66f379bcde6f379bcde6f379bcde6f379bcde6f359acd66b359acd66b359acd66b359a)
(.leaf 32 0xce673399cce673379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379bcde6f379b)))
(.join 2428928
(.join 2365440
(.leaf 31 0x673399cce673399cce673399cce673399cce673399cce673399cce673399cce673399c)
(.leaf 31 0x6773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dce673399cce673399c))
(.join 2492416
(.leaf 31 0x67b3d9ecf67b3d9ecee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)
(.leaf 32 0xcf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9e))))
(.join 2813952
(.join 2684928
(.join 2621440
(.leaf 31 0x67f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3d9ecf67b3d9ecf67b3d9e)
(.leaf 31 0x683419fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9f))
(.join 2748416
(.leaf 31 0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0)
(.leaf 32 0xd0e8743a1d0e8743a1d0e8743a1d0e8341a0d068341a0d068341a0d068341a0d068341a0)))
(.join 2940928
(.join 2877440
(.leaf 31 0x68743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1)
(.leaf 31 0x68b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b43a1d0e8743a1d0e8743a1))
(.join 3004416
(.leaf 31 0x68b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2)
(.leaf 32 0xd1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d168b45a2)))))
(.join 3581952
(.join 3325952
(.join 3196928
(.join 3133440
(.leaf 31 0x69347a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3)
(.leaf 31 0x69349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4))
(.join 3260416
(.leaf 31 0x6974ba5d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4)
(.leaf 32 0xd2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)))
(.join 3452928
(.join 3389440
(.leaf 31 0x69b4da6d36974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5)
(.leaf 31 0x69b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6))
(.join 3516416
(.leaf 31 0x69f4fa6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6)
(.leaf 32 0xd3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7))))
(.join 3837952
(.join 3708928
(.join 3645440
(.leaf 31 0x69f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7)
(.leaf 31 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a34fa7))
(.join 3772416
(.leaf 31 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)
(.leaf 32 0xd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a8d46a351a8d46a351a8)))
(.join 3964928
(.join 3901440
(.leaf 31 0x6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9)
(.leaf 31 0x6ab55aad56ab55aad56ab55aad56ab53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9))
(.join 4028416
(.leaf 31 0x6ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)
(.leaf 32 0xd5eaf55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aa)))))))
(.join 6141952
(.join 5117952
(.join 4605952
(.join 4349952
(.join 4220928
(.join 4157440
(.leaf 31 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 31 0x6af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab))
(.join 4284416
(.leaf 31 0x6b359acd66b359acd66b359acd66b359acd66b359abd5eaf57abd5eaf57abd5eaf57ab)
(.leaf 32 0xd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)))
(.join 4476928
(.join 4413440
(.leaf 31 0x6b75bacd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359ac)
(.leaf 31 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad))
(.join 4540416
(.leaf 31 0x6b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)
(.leaf 32 0xd76bb5daed76bb5daed76bb5daed76b75badd6eb75badd6eb75badd6eb75badd6eb75bad))))
(.join 4861952
(.join 4732928
(.join 4669440
(.leaf 31 0x6bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae)
(.leaf 31 0x6bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5dae))
(.join 4796416
(.leaf 31 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5daed76bb5daed76bb5dae)
(.leaf 32 0xd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)))
(.join 4988928
(.join 4925440
(.leaf 31 0x6bf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf)
(.leaf 31 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d7ebf5faf))
(.join 5052416
(.leaf 31 0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)
(.leaf 32 0xd86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0)))))
(.join 5629952
(.join 5373952
(.join 5244928
(.join 5181440
(.leaf 31 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b0)
(.leaf 31 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1))
(.join 5308416
(.leaf 31 0x6c763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1)
(.leaf 32 0xd96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c763b1)))
(.join 5500928
(.join 5437440
(.leaf 31 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2)
(.leaf 31 0x6cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2))
(.join 5564416
(.leaf 31 0x6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecb65b2d96cb65b2)
(.leaf 32 0xd9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3))))
(.join 5885952
(.join 5756928
(.join 5693440
(.leaf 31 0x6cf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3)
(.leaf 31 0x6d369b4da6d369b4da6d369b4da6d369b4da6d367b3d9ecf67b3d9ecf67b3d9ecf67b3))
(.join 5820416
(.leaf 31 0x6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 32 0xda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)))
(.join 6012928
(.join 5949440
(.leaf 31 0x6d76bb5daed76bb4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4)
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))
(.join 6076416
(.leaf 31 0x6d76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5)
(.leaf 32 0xdaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5))))))
(.join 7165952
(.join 6653952
(.join 6397952
(.join 6268928
(.join 6205440
(.leaf 31 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5daed76bb5daed76bb5)
(.leaf 31 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6))
(.join 6332416
(.leaf 31 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)
(.leaf 32 0xdbedf6fb7db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6)))
(.join 6524928
(.join 6461440
(.leaf 31 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 31 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))
(.join 6588416
(.leaf 31 0x6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7)
(.leaf 32 0xdc6e371b8dc6e371b8dc6e371b8dc6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7))))
(.join 6909952
(.join 6780928
(.join 6717440
(.leaf 31 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 31 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8))
(.join 6844416
(.leaf 31 0x6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)
(.leaf 32 0xdcee773b9dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8)))
(.join 7036928
(.join 6973440
(.leaf 31 0x6e773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 31 0x6e773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))
(.join 7100416
(.leaf 31 0x6e773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 32 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)))))
(.join 7677952
(.join 7421952
(.join 7292928
(.join 7229440
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6e773b9dcee773b9dcee773b9dcee773b9dcee773b9)
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))
(.join 7356416
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 32 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)))
(.join 7548928
(.join 7485440
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))
(.join 7612416
(.leaf 31 0x6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba)
(.leaf 32 0xdd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75ba))))
(.join 7933952
(.join 7804928
(.join 7741440
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77badd6ef77bb)
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb))
(.join 7868416
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb)
(.leaf 32 0xddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb)))
(.join 8060928
(.join 7997440
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb)
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb))
(.join 8124416
(.leaf 31 0x6ef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb)
(.leaf 32 0xddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bbddeef77bb))))))))
theorem cert33 : stopOK data33 cut33 = true := by decide +kernel

def Logged (tr ct : Tree) := (tr=data0 ∧ ct=cut0) ∨
(tr=data1 ∧ ct=cut1) ∨
(tr=data2 ∧ ct=cut2) ∨
(tr=data3 ∧ ct=cut3) ∨
(tr=data4 ∧ ct=cut4) ∨
(tr=data5 ∧ ct=cut5) ∨
(tr=data6 ∧ ct=cut6) ∨
(tr=data7 ∧ ct=cut7) ∨
(tr=data8 ∧ ct=cut8) ∨
(tr=data9 ∧ ct=cut9) ∨
(tr=data10 ∧ ct=cut10) ∨
(tr=data11 ∧ ct=cut11) ∨
(tr=data12 ∧ ct=cut12) ∨
(tr=data13 ∧ ct=cut13) ∨
(tr=data14 ∧ ct=cut14) ∨
(tr=data15 ∧ ct=cut15) ∨
(tr=data16 ∧ ct=cut16) ∨
(tr=data17 ∧ ct=cut17) ∨
(tr=data18 ∧ ct=cut18) ∨
(tr=data19 ∧ ct=cut19) ∨
(tr=data20 ∧ ct=cut20) ∨
(tr=data21 ∧ ct=cut21) ∨
(tr=data22 ∧ ct=cut22) ∨
(tr=data23 ∧ ct=cut23) ∨
(tr=data24 ∧ ct=cut24) ∨
(tr=data25 ∧ ct=cut25) ∨
(tr=data26 ∧ ct=cut26) ∨
(tr=data27 ∧ ct=cut27) ∨
(tr=data28 ∧ ct=cut28) ∨
(tr=data29 ∧ ct=cut29) ∨
(tr=data30 ∧ ct=cut30) ∨
(tr=data31 ∧ ct=cut31) ∨
(tr=data32 ∧ ct=cut32) ∨
(tr=data33 ∧ ct=cut33)

theorem with_stop {s t tr w} (h : Listed s t tr) (hw : Stored tr w) :
    ∃ ct j, Logged tr ct ∧ Pair tr ct w j ∧ fits w j = true := by
  have kt : ∃ ct, Logged tr ct ∧ stopOK tr ct = true := by
    unfold Listed at h
    unfold Logged
    rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨cut0,(Or.inl ⟨rfl,rfl⟩),cert0⟩
    · exact ⟨cut1,(Or.inr (Or.inl ⟨rfl,rfl⟩)),cert1⟩
    · exact ⟨cut2,(Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),cert2⟩
    · exact ⟨cut3,(Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),cert3⟩
    · exact ⟨cut4,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))),cert4⟩
    · exact ⟨cut5,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))),cert5⟩
    · exact ⟨cut6,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))),cert6⟩
    · exact ⟨cut7,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))),cert7⟩
    · exact ⟨cut8,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))),cert8⟩
    · exact ⟨cut9,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))),cert9⟩
    · exact ⟨cut10,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))),cert10⟩
    · exact ⟨cut11,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))),cert11⟩
    · exact ⟨cut12,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))),cert12⟩
    · exact ⟨cut13,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))),cert13⟩
    · exact ⟨cut14,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))),cert14⟩
    · exact ⟨cut15,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))),cert15⟩
    · exact ⟨cut16,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))),cert16⟩
    · exact ⟨cut17,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))),cert17⟩
    · exact ⟨cut18,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))),cert18⟩
    · exact ⟨cut19,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))),cert19⟩
    · exact ⟨cut20,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))),cert20⟩
    · exact ⟨cut21,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))),cert21⟩
    · exact ⟨cut22,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))),cert22⟩
    · exact ⟨cut23,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))))),cert23⟩
    · exact ⟨cut24,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))))),cert24⟩
    · exact ⟨cut25,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))))))),cert25⟩
    · exact ⟨cut26,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))))))),cert26⟩
    · exact ⟨cut27,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))))))))),cert27⟩
    · exact ⟨cut28,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))))))))),cert28⟩
    · exact ⟨cut29,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))))))))))),cert29⟩
    · exact ⟨cut30,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))))))))))),cert30⟩
    · exact ⟨cut31,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))))))))))))))))))))))),cert31⟩
    · exact ⟨cut32,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))))))))))))))))))))))))),cert32⟩
    · exact ⟨cut33,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))))))))))))))))))))))))))))))),cert33⟩

  obtain ⟨ct,mem,ok⟩ := kt
  obtain ⟨j,m,f⟩ := stop_spec hw ok
  exact ⟨ct,j,mem,m,f⟩
end T4.Witness
#print axioms T4.Witness.chk_spec
#print axioms T4.Witness.stop_spec
#print axioms T4.Witness.with_stop
