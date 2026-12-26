needs "/work/arithmetic/pipeline.ml";;

let ff_bfi30 = new_definition
 `ff_bfi30 (w:int64):int64 = word_insert w (30,30) (word_ushr w 32)`;;

let ff_body_lookahead_words = new_definition
 `ff_body_lookahead_words d f g (st:armstate) <=>
   read X4 st = word_or
    (word_subword
      (word_add
        (word_mul (iword(--(x24_mat2 12 (d,f,g)$1$1)))
          (ff_bfi30 (word_subword (read Q0 st) (0,64))))
        (word_mul (iword(--(x24_mat2 12 (d,f,g)$1$2)))
          (ff_bfi30 (word_subword (read Q0 st) (64,64)))):int64)
      (24,24)) (word 0xffffffe000000000) /\
   read X5 st = word_or
    (word_subword
      (word_add
        (word_mul (iword(--(x24_mat2 12 (d,f,g)$2$1)))
          (ff_bfi30 (word_subword (read Q0 st) (0,64))))
        (word_mul (iword(--(x24_mat2 12 (d,f,g)$2$2)))
          (ff_bfi30 (word_subword (read Q0 st) (64,64)))):int64)
      (24,24)) (word 0xc000000000000000)`;;
