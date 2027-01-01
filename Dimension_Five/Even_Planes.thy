theory Even_Planes
  imports Lines Even_Pairs
begin

section \<open>Covariant pairs of even vectors\<close>

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemma large_residues: "(5 :: 5) = 0" "(6 :: 5) = 1" "(7 :: 5) = 2" "(8 :: 5) = 3"
  by simp_all

lemma correlations:
  fixes a s :: 5
  assumes C: "covariant_pair \<omega> \<tau> x y"
  shows "5 * (\<Sum>u\<in>UNIV. cnj (x $ (u + a)) * x $ u * (y $ (u + s + a) * cnj (y $ (u + s))))
     = (if a = 0 then 1 - of_real \<tau> else 0) + (if s = 0 then 5 * of_real \<tau> else 0)"
  using covariant_correlation[OF p5 \<omega> C, where a = a and s = s] by simp

lemma even_pair_of_covariant:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
  shows "even_pair ((1 + 4 * \<tau>) / 5) ((1 - 6 * \<tau>) / 5) (x $ 0) (x $ 1) (x $ 2) (y $ 0) (y $ 1) (y $ 2)"
proof -
  define p q r p' q' r' where v: "p = x $ 0" "q = x $ 1" "r = x $ 2" "p' = y $ 0" "q' = y $ 1" "r' = y $ 2"
  note E = correlations[OF C, unfolded sum_five]
  have 00: "5 * (p * p' * cnj (p * p') + 2 * (q * q' * cnj (q * q')) + 2 * (r * r' * cnj (r * r'))) = 1 + 4 * of_real \<tau>"
    using E[of 0 0] by (simp add: X Y v large_residues) algebra
  have 02: "5 * (cnj p * p * r' * cnj r' + cnj q * q * r' * cnj r' + cnj r * r * q' * cnj q' + cnj r * r * p' * cnj p' + cnj q * q * q' * cnj q') = 1 - of_real \<tau>"
    using E[of 0 2] by (simp add: X Y v large_residues) algebra
  have 20: "5 * (cnj r * p * r' * cnj p' + cnj r * q * r' * cnj q' + cnj q * r * q' * cnj r' + cnj p * r * p' * cnj r' + cnj q * q * q' * cnj q') = 5 * of_real \<tau>"
    using E[of 2 0] by (simp add: X Y v large_residues) algebra
  have 04: "5 * (cnj p * p * q' * cnj q' + cnj q * q * p' * cnj p' + cnj r * r * q' * cnj q' + cnj r * r * r' * cnj r' + cnj q * q * r' * cnj r') = 1 - of_real \<tau>"
    using E[of 0 4] by (simp add: X Y v large_residues) algebra
  have 40: "5 * (cnj q * p * q' * cnj p' + cnj p * q * p' * cnj q' + cnj q * r * q' * cnj r' + cnj r * r * r' * cnj r' + cnj r * q * r' * cnj q') = 5 * of_real \<tau>"
    using E[of 4 0] by (simp add: X Y v large_residues) algebra
  have 41: "p * p' * cnj (q * q') + q * q' * cnj (p * r' + r * p') + r * r' * cnj (q * r' + r * q') = 0"
    using E[of 4 1] by (simp add: X Y v large_residues) algebra
  have 32: "p * p' * cnj (r * r') + q * q' * cnj (q * r' + r * q') + r * r' * cnj (p * q' + q * p') = 0"
    using E[of 3 2] by (simp add: X Y v large_residues) algebra
  note e43 = E[of 4 3] and e34 = E[of 3 4]
  have 6: "2 * (q * q') * cnj (r * r') + (p * r' + r * p') * cnj (q * r' + r * q') + (q * r' + r * q') * cnj (p * q' + q * p') = 0"
    using e43 e34 by (simp add: X Y v large_residues) algebra
  have 9: "(r * p' - p * r') * cnj (q * r' - r * q') = (q * r' - r * q') * cnj (p * q' - q * p')"
    using e43 e34 by (simp add: X Y v large_residues) algebra
  have R: "a = b / 5" if "5 * z = of_real b" "complex_of_real a = z" for a b z
  proof -
    have "complex_of_real (5 * a) = of_real b" using that by simp
    hence "5 * a = b" by (simp only: of_real_eq_iff)
    thus ?thesis by simp
  qed
  show ?thesis unfolding even_pair_def v[symmetric]
  proof (intro conjI)
    show "(cmod (p * p'))\<^sup>2 + 2 * (cmod (q * q'))\<^sup>2 + 2 * (cmod (r * r'))\<^sup>2 = (1 + 4 * \<tau>) / 5"
      by (rule R[where z = "p * p' * cnj (p * p') + 2 * (q * q' * cnj (q * q')) + 2 * (r * r' * cnj (r * r'))"])
        (use 00 in simp, simp only: of_real_add of_real_mult of_real_numeral cmod2)
    show "2 * (cmod (q * q'))\<^sup>2 + (cmod (p * r' + r * p'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 = (1 + 4 * \<tau>) / 5"
      by (rule R[where z = "2 * (q * q' * cnj (q * q')) + (p * r' + r * p') * cnj (p * r' + r * p') + (q * r' + r * q') * cnj (q * r' + r * q')"])
        (use 02 20 in \<open>simp, algebra\<close>, simp only: of_real_add of_real_mult of_real_numeral cmod2)
    show "2 * (cmod (r * r'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 + (cmod (p * q' + q * p'))\<^sup>2 = (1 + 4 * \<tau>) / 5"
      by (rule R[where z = "2 * (r * r' * cnj (r * r')) + (q * r' + r * q') * cnj (q * r' + r * q') + (p * q' + q * p') * cnj (p * q' + q * p')"])
        (use 04 40 in \<open>simp, algebra\<close>, simp only: of_real_add of_real_mult of_real_numeral cmod2)
    show "(cmod (r * p' - p * r'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = (1 - 6 * \<tau>) / 5"
      by (rule R[where z = "(r * p' - p * r') * cnj (r * p' - p * r') + (q * r' - r * q') * cnj (q * r' - r * q')"])
        (use 02 20 in \<open>simp, algebra\<close>, simp only: of_real_add cmod2)
    show "(cmod (p * q' - q * p'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = (1 - 6 * \<tau>) / 5"
      by (rule R[where z = "(p * q' - q * p') * cnj (p * q' - q * p') + (q * r' - r * q') * cnj (q * r' - r * q')"])
        (use 04 40 in \<open>simp, algebra\<close>, simp only: of_real_add cmod2)
  qed (rule 41 32 6 9)+
qed

lemma no_odd_pair:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 0 = 0" "x $ 4 = - x $ 1" "x $ 3 = - x $ 2" and Y: "y $ 0 = 0" "y $ 4 = - y $ 1" "y $ 3 = - y $ 2"
  shows "1 + 4 * \<tau> = 0"
proof -
  define q r q' r' where v: "q = x $ 1" "r = x $ 2" "q' = y $ 1" "r' = y $ 2"
  let ?B = "q * q'" and ?D = "r * r'" and ?S = "q * r' + r * q'"
  note E = correlations[OF C, unfolded sum_five]
  have 1: "5 * (2 * (?B * cnj ?B) + 2 * (?D * cnj ?D)) = 1 + 4 * of_real \<tau>" using E[of 0 0] by (simp add: X Y v large_residues) algebra
  have 2: "5 * (2 * (?B * cnj ?B) + ?S * cnj ?S) = 1 + 4 * of_real \<tau>" using E[of 0 2] E[of 2 0] by (simp add: X Y v large_residues) algebra
  have 3: "5 * (2 * (?D * cnj ?D) + ?S * cnj ?S) = 1 + 4 * of_real \<tau>" using E[of 0 4] E[of 4 0] by (simp add: X Y v large_residues) algebra
  have 4: "?B * cnj ?D = 0" using E[of 4 3] E[of 3 4] by (simp add: X Y v large_residues) algebra
  have "?B * cnj ?B = ?D * cnj ?D" using 2 3 by algebra
  hence "?B = 0 \<and> ?D = 0" using 4 by (metis complex_cnj_zero_iff mult_eq_0_iff)
  hence "5 * (2 * (0 * cnj 0) + 2 * (0 * cnj 0)) = 1 + 4 * complex_of_real \<tau>" using 1 by (simp only:)
  hence "complex_of_real (1 + 4 * \<tau>) = 0" by simp
  thus ?thesis by (simp only: of_real_eq_0_iff)
qed

text \<open>If the components $1$ and $2$ of two even vectors are proportional, then $t=0$.\<close>

lemma proportional_even_pair:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
    and l: "1 - 6 * \<tau> \<noteq> 0" and z: "x $ 1 * y $ 2 = x $ 2 * y $ 1"
  shows "\<tau> = 0"
proof -
  note E = even_pair_of_covariant[OF C X Y]
  have l': "(1 - 6 * \<tau>) / 5 \<noteq> 0" using l by simp
  show ?thesis
  proof (cases "x $ 1 = 0 \<and> x $ 2 = 0")
    case True
    have "(1 + 4 * \<tau>) / 5 = (1 - 6 * \<tau>) / 5" using even_pairD(2)[OF E] even_pairD(7)[OF E] True by simp
    thus ?thesis by simp
  next
    case False
    have "\<exists>s. y $ 1 = s * x $ 1 \<and> y $ 2 = s * x $ 2"
    proof (cases "x $ 1 = 0")
      case True
      thus ?thesis using z False by (intro exI[of _ "y $ 2 / x $ 2"]) simp
    next
      case False
      thus ?thesis using z by (intro exI[of _ "y $ 1 / x $ 1"]) (simp add: field_simps)
    qed
    then obtain s where s: "y $ 1 = s * x $ 1" "y $ 2 = s * x $ 2" by blast
    have "(1 + 4 * \<tau>) / 5 = (1 - 6 * \<tau>) / 5" by (rule proportional_pair[OF E[unfolded s] l'])
    thus ?thesis by simp
  qed
qed

end

end
