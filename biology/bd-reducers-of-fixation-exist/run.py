"""Exhaustive certificate: no connected unweighted graph on N <= 8
vertices is a Bd (birth-death) reducer of fixation.

Claim interval [8, 8] is the exhaustive bound attained. This is
explicitly NON-PROGRESS for the problem: partial progress is counted
only from N0 >= 10, and the brief already reports a curator float
scan over N <= 7. It does not decide whether Bd reducers exist
(weighted graphs, or N >= 9, remain open).

Method (exact, stdlib only)
---------------------------
For each N = 3..8 the embedded data lists adjacency bitmasks
(edge order lexicographic: (0,1),(0,2),...,(N-2,N-1); bit e set iff
edge e present), packed as little-endian uint32 and base85-encoded.
The script verifies, for every N:
  * the count equals the known number of connected unlabelled graphs
    (OEIS A001349: N=3..8 -> 2, 6, 21, 112, 853, 11117);
  * masks are distinct, degree sequences nonincreasing, connected;
  * each mask is maximal among its relabelings with nonincreasing
    degree sequence (canonical representative). Isomorphic graphs
    have the same such maximum, so distinct canonical masks are
    pairwise non-isomorphic; with the cited count this exhausts all
    connected unweighted graphs on N vertices. (N=1,2 are trivial:
    the only connected graphs are regular, see below.)

Non-reducer certificate per graph G (uniform initialization):
  * If G is regular, Phi_G = Phi_0 exactly: the mutant-set chain
    depends only on |S| (total add and remove rates out of S are
    equal, both (1/d) * (#edges crossing the cut) up to the fitness
    factors r and 1), giving the Moran birth-death chain. Hence G
    is not a reducer (reduction requires strict inequality).
  * Otherwise the script computes the exact rational derivative
    Phi_G'(1) and checks Phi_G'(1) != Phi_0'(1) = (N-1)/(2N).
    A reducer must satisfy Phi_G(r) < Phi_0(r) on both sides of
    r = 1 with Phi_G(1) = Phi_0(1) = 1/N, forcing equal
    derivatives; unequal derivatives give Phi_G(r) >= Phi_0(r) for
    r on one side of 1, so G is not a reducer.

Derivative formula. Write d_i for degrees, Z = sum_i 1/d_i.
Perturbing the mutant-set absorption probabilities at r = 1 gives
(L1 u0)(S) = C(S)/(N Z) with C(S) = sum_{i in S, j not in S}
1/(d_i d_j) over edges, where u0(S) = sum_{i in S} (1/d_i)/Z is the
neutral fixation probability. Hence Phi_G'(1) equals the expected
occupation sum of C(S_t)/(N Z) for the neutral chain from a uniform
singleton. By voter-model duality (ancestral lineages: the lineage
at x jumps to a neighbour z with probability 1/(N d_z) per step,
coalescing on meeting), averaging over the initial singleton gives

    Phi_G'(1) = 2/(N^2 Z) * sum_{edges (i,j)} tau_ij/(d_i d_j),

where tau_ij is the expected coalescence time (in steps) of
lineages started at i and j. The tau system over unordered pairs is
solved exactly by fraction-free (Bareiss) integer elimination with
rational back-substitution; no floating point is used anywhere.
"""
import base64
import itertools
import json
import math
import struct
from fractions import Fraction

DATA = {
    3: (
        "0{{R32LJ#7"
    ),
    4: (
        "2LJ#74*&oF6951J9{>OVGXMYpKL7v#"
    ),
    5: (
        "4*&oF9{>OVKL7v#M*si-"
        "R{#J2egFUfe*gdgs{jB1zW@LL{{R30BLM&aHvs?uKLG#${{a917XknP9|8aXR{{V4BLe^cHv<3wKLY>&{{sL3"
    ),
    6: (
        "9{>OVKL7v#e*gdg{r~^~{{R304*>uGF984mZUF!QZvg-RhXDWp{s900{{a91TLJ(8djbFee*ypi{{jF2O9KD^Zvy}ThXVir{sRC2"
        "{{sL3e*^#kZv_AV{{{d6{|5j7EeHSrZwLSYhX?=wrw9N5?g#(??+5?@{|Ep8?+O3_{|W#AeGC8q#|!`fPYnP7Zw&wd&kq0q-"
        "wyx){|^8FKM()_w-5jTFA)F$dlCQuQxpIIcN72se-r=!ZxsLle-"
        "!`#{}uoM{}%uNrx*YLZyf*t{~rJVFCYK_ryu|TuOk2eLnHtIXCwdsZzKQ!e<T0^ZzTW#?<N2M|0Vzc|0e(d?kE5N?<fEO%PIf>?<"
        "xQQr#JurZ#@72|33f#Z$JP5e?R~LZb1M5Z$SV6OF{quZ$bb7dqMyJe?kBN??M0o|3Ux&OG5wvZ$kh8heH4W{zCu&|3d%(XG8!1Z%"
        "6<D?@9mw|4IM=Cr|(Ydr|-ZXH)<HcT@lXFJJ%wr(gg8Lu3E|XJh~XZ)5-fe`EjvZ)E@g?`8l1|7HLH|7QRI?q~o2?`Qx3?`i-"
        "5r+5GWZ+!p&|9=1g"
    ),
    7: (
        "KL7v#e*gdg{{R30{s900{{a91{sRC2{{sL39|QmZUjzUE-UI*u-vj^v-UR>v-"
        "vs~w4+a1LP6hw~PX+)0{s#a6{|5j7y9fXP`3L|2`v?F4{|Ep8{|Nv9{tEyA{|f*Bn+yN|-wXf%-VFc%-wgl&4-"
        "NnTPYwV8{to~E{|^8F{}2EG_YnX9-xL4<br}Evvl##Y_Za{H{}})P{~G`R-yHw|{vQAU{~rJV{~-VX-X#D4-z5M5|0w_f-"
        "z@+D{V)IkuQC7t?=k=Y-829Ik2U}R{W$;tuR8z$zdHZ`|2qHxpFaQqzdrx~|33f#T|fW;-#`EW-a!BW-"
        "$4KX4?+L{PeK3y&q4qI2SWe=-a`NY-$MWZ{zCu&|3d%(-$?)fi%I|h&q@FQ-b(-g-%9`h|4RS>-"
        "B17kmr(!!k5T{t&r$#Yk6Qo$pIZO`zgqwR-&+6x|62e6pI-m~hhYE!k6{1+pJ4z1zhM9X&tU)n-(dg%{9yn9{b2wA|6u?Cj$;4-"
        "k7ED;pJf05-(>&*{b>LIk81z`pKSmD-)#T@jdB10opb;Ik9Gh6oqGTPy?X!voqYfRpML-Vyng@yy?+1zzkdJ#|9=1ge}Di0cYy!^"
        "UxWYvR)qinSA_roPKE#gPlf;h`-lJlSB(GwPmTZpvycD)^N;`l_mBVp|BwIx_mKbq|B?Uzlav4e*OUMN-;@9V2bKT;-j)CW-"
        "<ALX{+0j$|CRs%vzY(@_n80y|Cs;)|C;~+-<<#e-"
        "<|*f|DFH<7oPwCH=h6icb@<N{+|E<|DON=_ptx~@3H^@|GNMH|GxkLSHS=PPr?8I&(Z(@-_ig8|Iz>e-_`&C-`fBH|Jwin&*1<7-"
        "{AlN|KR`t-sJ!Q-{k-R-|YYZm-PSukM;lnpZ@>=zyAOL|Nj60`w0O6ZwmncUkw2O{}2HH?-Bt3-xL7=`4|BJ{}}-Q{~G}S-"
        "yHz}{vQDV{~rMW?jZpH?;!yIt0@5h?<oNQPfGy+&r$&Z-&+9y|62h7&tU-"
        "o>!1MuXQ2TA`>6o{Z?6FW@3H{^@3sK||GNPI|GxnM|Nj91UjPCC+W-OpPXYn}SqK6E+Xw;xPYVJ7Ukd^Ne+vQtUJn8QUk?HR-w*-"
        "-&k_Ov-x&e`-x~q|{~H1Tiy#63&maN-2O$CgM<D_L&LIK-&mjT;-ys43{~-bZ-X#J6-z5S7T`2+pizxyCn<)YSyD0(y&nW@`-"
        "zfqB`zZnd|0x0hT`d9tn=JwW-z@?F4=(}$-7o?Gk1_%P&oTl4?=k`ak2?YYpF08ozdHf|-#Y>T|2qNzpFaWs|33l%-a`Ta-"
        "$McbUrPc2n@a)!-%A1j-&+Cz-(dm(pML@XN1*}$`>6r|_pt&1&$0pl-@5_;|GNSJ|GxqNU&{gj-_imA-"
        "`fHJTMYvM+Ykc)`w#;FM-c-6R}ljMcM$^sR}}*QPZk3J`xyfOUmpVie;)$?Pay*U&oKi4-!TIK|1kpq-!%gOUqJ%^PeTI$-"
        "%$eqO;Q5@i&6ss&r$;b2U7z8-cthr-%|qs|5F11n_B|_yITVQ-&+F!|62n9i(vx*&tU@q-*p23OTq&HTgw9g`{4rsPvZjsU*!V;-"
        "}3_i|MLR?-}M6k|Mvp`yZ-|K|NjF3{{RF4?g9h=?*aq>-UI{y-vk5z`v?R8{|E#C{|N*Ds|o}F?+OF}Ckq4s{tE;E{|f{F+YAH%-"
        "wXr*-VFo*-wgx+4-NzXPYwhC{tpBI{|^KJ_Zb8L?;r#K&m;r@?<oWT|0x6j-z@|H|1AUn-#`Qa&O!tL&q4$M-"
        "$?`ji%J9l&q@RU2TKG1-b(}k-%A7l{!0V^|4Re_hhYQ&{b>XMk81<~uWJMVpKSyH-)#f{`-"
        "lVp+l&MNSB(S!PmTlt_mBht*OUYR_n8C$-<|{j|DFT@-|YkdZvX`VX8{EOPXq-3>j(t^qYwoE=MV(|?+^t5{}2TL?-B(7&lCj!-"
        "xLJ^{}crP?iK|A?-m6B?->OE{}}}U{~HAW-yH=2{~ZMYZ5{;x?;ZsJCm#g>{vQPZ{~rYa?jZ#L?;!;M?j;2P?<EBQ?<oZU?=1xYM"
        "?nPu_fZ7^&r$^d?@|Q--&6$v-&+L$|62tB-"
        "(3X&|6c_F&tU}s?_mW1uYUyqXQ2fEXQc%I@3I8|@3sX1|GNbM|GxzQ@Ad@%|NjL5+Xw~#&maZ>&nX4~-zf$F|0xCl-z^3J-b)4m-"
        "%ADnPfG^?&r$~f-&+R&|62zD&tV4u|NjR7-v9^z&H@Mk&jJVln+OO1+Xx5%-v|f*-w6l+iwXz;&k6_t2MY)Q-U|o--wOx;{tE~I{"
        "|g8J*ANH*-yR46&maf@&nXB1-zf+H|0xIn-z^9L-b)Ao-%AJpms<z`k8213SAYlrM}i0d+lUAN`-"
        "%tvSBnS$cZ&!BUycX>*N_MR*OCYT_mT(z-<}8nSIY<h*U|_8&*BIG-|Gkf|LX_<PXGx3M*#@{PYVeEgAfS-#}Eks&kzX!-"
        "w+7^{}2fP_YnyI&k_j$?-B_B-xLV|br}f&vl$5h&lw2--x&!2_ZbNQ{}~AY-x~=4{~HMa-yI16{vQbd{~rke&LIf^&mjo_izx{J&"
        "nXE2?<olYPfG~^&r%5h-&+X)|62(F&tVAw^N<Mucb^FWN1+J-`>6>4_pu28&$0;s@3IL1-@6F_|GNnQ|Gx<U|NjX9-x3M{-x~@5-"
        "XRJA-ysSB-zf?J-7pFOmoW+ek1`4X&oT-Ck2?wgpF0WwzdH&5-#ZEb|2ql*pFau!SD^|3PofF{&$0>t-?9n-|FQ}I-?j<>-"
        "@6I`|GNqR-&+d+&j<_v-v|r<{|F2K_X!LD&k76x-wX@@&q@pc^N0)p_nr&@#}Eww_ZbZU&nXQ6?<oxc+XxN-*ANZ>-"
        "yRMC&max}&nXT7-zg3N|0xat-z^RR-%AbvSIZ6n*U}CE&r%Nn-&+p=|630L&tVS$|NjpF-T@E*-vJN+{s9mG{{avH-"
        "USc<-vtl=-w6-^{|OKP-VG1{-whA|-w+T0{}2!W_Yn{P&k_&--xLr4br}!<vl$Qo-x&}9_ZbiX{}~Vf-y0AB{~Hhh-yIMD{vQwk{"
        "~r(l&LI#0&mj;1&nXZ9hcOTU{W%Z-k2??muR9O`-a!xm-$4)n-$@Vv-B1t!mr)P^k5Ui-&r%Qok6RD`pIZ<BzgrLh-"
        "&+s>|633MpI;CFk6{o1&tVV%oqZ4hUw{w*e}E7GSAh@!Pl6BtUxW|<R)r7%SA`G&PKFQwPlgZx+lUYV`-"
        "l(#SB($=PmT}(laLSq*N_kZ-;fXh_mB_(|Bw&>_mL0)&yo-T-;xjj|B?^@*OU+d-;@vl-j)ym-<A*nvzZV8-<c2q_n8m?|CtZ~-"
        "<uEs|C<m1-<=Qu-<}Wv|DF&47oQLS{+|#4|DO;5N1+e^_puNF&$18z@3Ig8-@6b1|GN+X|Gy9bSHTbfPr?uY&(aV8-_j5O|I!cu-"
        "_{TS-`fxX|Jx7%&*2aN-{BAd|KSh--{lYh-|Y|pm-P?;kM<A%pZ^d5zyA;b|NjsG&kzv+&lwQ_-x(1A{}~Yg-yIPEPYV(N-"
        "w+Z2&k_;<-x(4B-y0GD{~Hnj&LI*2&mj^3izyNS&nXfBk2?|o-&+y@N1+k``>7HD_puTH&$1E#-@6h3|GN?Z|GyFdU&|5z-_jBQ-"
        "`f%ZM-dYM`xz4e&oL7K-%%3)-}Ms!&j1tviwG0|&j=I%&j}O&-w6}|{|OWT-VGE0-whN1#}E_%_Zbub&nXlD?<o`j-"
        "$@hzM}QOn+lUkZ`-l_(+l&+dSB(?^PmUA-$B+~N*N_wd_mC6-*OU|h_n8y`-<}iz|DF^8-|Z9t&kz*=?+_IL&lD8^&lwc}-"
        "x(DE?->;U{}~kk-yIbI{~Z+o-(3{|&nXrF-"
        "vAf@&H@+!&jJ_#n+O;H+Xxr{-v}50-w7B1iwYP3&k7g-2MZVg-U}E2-wPN3{tFlY{|guZ&mb58&nXxH-"
        "zgXX|0x&%-z^vb-b)w&-%A((k82nJ+lUwd*N_+h-<}u%PXHMJM*$fCPYW3UgAf@2#}F9+&kz{^-w+u9{}34f&k`8`?-CgR-xL`D&"
        "lwp2-x(PI{}~wo-y0bK{~H+q-yInM{vR0t{~s9u&LJ59&mkEAizyiZ&nX!I?<pAoPfHm9&r%rx-"
        "&+{~|63UV&tVw=N1+)2`>7cK&$1Z+@3I*H-@6$A|GOCg|Gyak|Nj{P-y0eL-ys?R-zgdZ-7p#ek1`qn&oUYSk2@LwpF0`=zdITL-"
        "#Z!r|2rB0pFbJ^&$1c--@6(B|GOFh-&-31&j=g<-v}H4{|Foa&k7s>-wYf8&q^Es#}FL=&nX=M?<pMs+Xx;2&mbNE&nX@N-"
        "zgpd|0x~--z^>h-%B0<&r%-%-&-F5|63mb&tV?`|NkEV"
    ),
    8: (
        "e*gdg{{R30{{a91{sRC2{{sL3{s#a6{|5j7{to~E{|^8FKM()_zYqWbz7YTbzYzccz7qfdzY_oez83%hzZU=i9~b}to)`cCpBMlD"
        "o*4iDpBVrE4;%mh{vQAU{~rJVdm#V-`5^!R`yl`T{~-VX|04hZ{wDwc|0e(d{x1Lk|1SUlJ23zNyD<O&zcBy+zB2#-"
        "zcT;;zBd2>zc&B?A2<L2pEv*j8aV&}8#w>~o;d&jpE&>k4?F+>{yzW!|33f#|3Lr%_d@^xzfk}Ho>>3@pIHC^^<n@3b7KGi^J4%2"
        "_hSG6|6>3E|7QRI{%-"
        "&P|8D>QzjFWpzIOlszjputop=BMpLqZP7kU5y4}1Us{(k@f|9=1g|APPk?uP&X?}q>YzLNj|zmos}|Dyl^@23C&zq0@U{lNeLZ^Z"
        "xr?8N{8?Zp59@5KNBXU6~lz0m*wFVz45uhjqmAK3r^pV<Ha{o?=t?d1RfW##|?XXgL_Z|492f9C)I@8<vj{O14w{pSDx|K|VzfA0"
        "VQ|L*_*FZTcdKlcCtzxMzDANv3RKK}p!KmPy#e*XXffBygg{{H{~|Nj60{s#d7{|5m8z83)izZU@j|0e+ezBd5?zc&E@e`f&z{AU"
        "3G{bvCH|7QUJUvB{bKX(BDzjpxue}e%4{DT1i{euAj|APSlUyA_%--`hNKa&9fypsU{y^{d|zmov~9-9FGADaOH{i6W@U#kHC-"
        ">U%ty|V!TAG-knUC99e-"
        "N^v}Pt5@U9oYc@edhrH{pSGyUF!h=U+)0`eD47OeeVGPfA0YR|L*|+J@)|sKmP#$eE$Ieeg6RffByjh|Nj91y#N9LzX1XOz5@aPz"
        "XJjQz6SyTzXt*U9|!^fod^N|p9lf~p9um0o(lp1p9=y24-"
        "5hTj|>6;z7GNbzYhWc{tp5G{|^EHxgi1ozas(wz9#|zzb66!ohSkT8z}++pD6+WpDO|YzApj*zb^s+{x1Rm|1Sany+Hy1H$wsdw?"
        "hH|A4viLpGg7$7fS*F4^099y<-"
        "9ZKW72}zh?pf6>0(i7i$6lA8P^tpKAgDA8!HxK5qg5KW_p6e{TW+zHb5mzi$En|8D{SK7RrLKYs!MKZ61Qyn_M&y@LV(zk>n*E{6"
        "gDFNXpEABzG2pNj$jy`usEFQ)<kAFBcYpQ{1@EyV%=9mxU!oyh_K56uDqJ?8=d9qR%BAMXMHJnsSkJ?{blKkotneD4APeeVJQfA0"
        "bSzwZJ7|L+0-KmP&%odE*?9|Hpbp92E`4+R4Nj|Bq&2L=NG4hI7O4+jGP9tQ&e9|r>fJ_iE;KL-"
        "N<e+L5qo(BT}p9cc~z6S#UzXt;V{09R7{Raa8{|5sA9uETm9}fcnJ{JQ3KNkZ4z83=kzZU}l4<`cvA14C<KPLkKe<uR~pC<zVzb6"
        "9#{3ind{U-we|0e?g9xnp`A1?y{KQ{vazc&K_4MhV09cKdoJ!b;|eP;sz{bvIJA8!KyJa+>CJ$C~DKX(HFzjp%w9fJb^J%a-PeS-"
        "r4y@LY){euGl4~GK)9E$@09g711ABzJ3pNj(kJd*<eJ(B|fKa&Fhzmo$1ADaUJ9jgNXJ+lJ<AG-qp9oYi_J?{emeeVMRJ@*3uKmP"
        "*&eE$Ogeg6XhfBypj|NjF3{{RF4_W}d}@&g0_^8*9`zYqifwh{yYw-"
        "N*Zo)`oGpBMxH`ym7X^CJWRyD<a+w=x6(pEv{nb3p_E@j(Ot^Fagv_dx^z|3L%*_d^5#|3w4<_D2K&_eTT({!Ih`|4jq{Gf@Npw^"
        "0NDzflALzEuPOzf}YP7gz)UmskV<o>>F{pIHO|zFh<Wzg+|X{#^tB|6K$C@nHl2b7KSm^J4@6_hSSA|6>FIb7uqq_h$qE|7QdM|7"
        "`>ScWwj#_ih9L{%-"
        "^T|8E2UzjFitzjXuvH+BR7w{`>ozIOxwzjp)xpLqlT7kUH$4}1gwAAAG=KYRoLe|!W0pL_%WzkCD$|9k`hzI_A$zkLJ%{(S@h|9u"
        "1iHhu&EH+}>Fc76l^cYXu__I?Ba_kIKb{(l4j|9=Dk_rnAL@5KZFuhj$qpV<Te@8<*n|K|h%|L+6<zxM<H{{I93|NjI4|3w7=_eT"
        "W)-%SMozf}bQ^=1VCb7utr_h$tF|7QgNzjp-y|APep-irkQ--`tRzmo+3->U@x^}_`K-"
        "N^+2SIY$ePt64Y{pSS$U+)C~fA0kV|L+9=KmP>)fByvl|NjL5w*m$Lp9ls3mkI^|j|>I?w?hU1zeNTB6G;XDmq`WypGgJ)pG^h;z"
        "D))IzfA@J|4jw}zFh_Yzg-"
        "3Zzh?#jpKAsHy=(>mzikEpH*N+1w{8XizHbHqzi$Qr|8E8Wy?h1$zkLP(H+}{Hzk>z<o{I(mpNj?npQ{D{oyi6O7t00!56uPuAMX"
        "YLKko(rfA0nWzwZVB|L+C>KmP^*p92Q~jRXe(j|B$+2L=ZKo(Bg2p9cp3z6S>YzXt~Z{s#vD{|5&Ez841ozZVAppC<<Zzb6L(|0f"
        "3kzc&W}y+sEA{Y3`=7e@yGH%A8mcSi>R_eTc+A58}UpG^k<KUD_+zf}hSH&+J$A6*9k{bvUNA8!W$HFgI8H+KgBKX(TJzjp@!y@L"
        "k;{euSp4~GW;ABzV7pNj_oKa&Rlzmo?59-9XMADagNAG-"
        "$t9oYu}J?{qqeeVYVJ@*FyKmP{+eE$akeg6jlfBy#n|NjR7`y&Vd?<NQUzcL5_t~Lk&uQmt(o;nBspE?Kt|3L@<??ngzzflMPu2l"
        "#CuT=;Do>>S0pIHb1`C$kE^J54A|6>RM?`H@A|7QpQ{%;5X|8EEYzjFuxt#k+gD|H9}uXP9jCw2$`zIO-!zjp`#8+ix-pLqxX4}1"
        "s!{(lGn|9=Po?t=&b?}G>cu9FA=uagJ>YoiDN>!Sz&@1qC+E3*gyud@gM54s2d=fem9@8<{rzxxOP|N964|7QsRzjp}$yCVt!uO<"
        "orw?hg5uSE&~pGgV;zh?>npKA&LzHbTuzi$cv|8EKauY(Ez{p$(<FYgKfZ|@2Kp92d3{bvgRA8!i)KX(fNzjq4&t27J%n>Y*r^J5"
        "GE>wyda=Yk9Xr;-"
        "c+kC+Sq>!S<+`=bm1`>PB9@2(60ueJ;TpSlbHzq$+n|GEqS?!F8F@4gHG=feyD@5KxN@68MVuhk3ypV<rmzu61`|Je)x?%fOk@7)"
        "Xl@8=8v|K|(<|L+U{zxNCPzxxaT|N9I8YyAuW@BIt_XZ{QT{{IXB|NjgC|L+X||NjjD`>PHBudWUNugwks@68SXzwZtJ|L+a}`zH"
        "?opDqsozcvp5zjqG+?}rZnpNkIwzmpFDKmQK^fBz2v|NjpF|0WOs`X>+o`zH_p-YyUT-!2dUzBUj5zcvs6|7Q>YzIPA+zjqJ-"
        "|AP<!-ir_b--{3czLO9DzmpIEd!rBl_@fX2`J)g3`=by5|DzB9-Kr1(TdNQN-"
        ">VP+Pp%LEJF^e~yR#4gzq1ekueJ~XAG#0#pSlnL@5K-RuhkF$pV<%qf9DVY@8=Kz{O1q={pSz>|K|_@U+)kA|L+h0Klcy-"
        "zxNOT{{IjF|NjsG-Ukr?-v<!@-zE_NTPG0!-zO0OA2tyHpEeNy-)9j3--8hVpOX;){pS$?U+)nBU;hyRza|m@o-"
        "PsqpDq#rzh@Evzk?D0o{JIypNkRzovIQ58><okpQ{o853Ujboyiga56uz)AMX+XKkpI%fA10izwZ(N|L+n2KmQT{o(B^Ep9d2F8z"
        "&P0pC=Ol4~G)~J@*p;yLA)*w{{c&pL`Sm`=b;9yR#GkueKBbpSlzP_rnwbx6>2=pV<@u|K}6{|L+t4zxNaX{{IvJ|Nj&K-"
        "zF6RpEeZ$-$fMwpH&qA-"
        ")9v7zwZ_R|L+z6+bS3UyD}I6`#~50_d*x|^FtT_+esJz*Gd=w&rBEqyHOYbw^A4YpI8_G@nRSN^J5qQ`(qdY`)3#c-"
        ")<NH|85unyK@)-zjhb^pL!SozJ3@0zkV11{(cw$|9%(%|HBvn@5dMb-^&;Pztb21`QsP>?dBK&Yv&jM@8=i*-"
        "vSu`+5;H?+XEQ@&juL)pAs1W*&-PL+annO*+Cfq-$NMy%|sahOGOy~&qWykM@AU{-bWb#-"
        "$xk$|3?`BpHmqCzE>FlzgHOm{#O|Q|5q6RTW1*nduJH{-)9*B`)3&d|7RHhJ9ilXdv_TCzjqk`|92SxAAT7CUw#<?-"
        "+mbYOM@8z&x08N-^&>Q-`g1gn<^Rrmr5D{k4zc>pKclezit`;|85!pzkV73pUWBmj|Lk6pGO-"
        "2zegJY|3@1DzgHUoy>=S_J9irZzjqq|z0(^2AKM!M>%|-Z=f)fW`{x`0zy2Hm|Na~R%LE+&+a?_VyEYvF`!*c_`)3^h-"
        "+mnc+k+hd`-2?-&xRcU--;aoyOSLN`;#32pPC&2-<ll&-^U#Q|HmBw-^(2U|IZx&zt<fA|JNM=-"
        "`gDk{@)z{|KA+|d+!|p|L+|Dd;c8(|Nk8TyOSRPpPC;4zt0~4|IZ%)zt<lC|KA?~d;cE*|NkEVzW^Wry8$2op9mlTjtn3Gj|?CHx"
        "ga0_yCEO|yCWa~za}66pDG{#3oIZ2k1QYno-"
        "QB&pDrK(zAhjDzb+sE{w^Q@|1KZ^zCIuTzdj%Uzd;}Xw?iNRpGhD9xnUpxwPGLuGh-kCw__jxzhfW(zh@u-"
        "pKBlhzHcA^zi%J_{%;@v|8F1wzk?tEo{Jy=pNk*>y`mrhJEI@~yQ3fgzoQ@kovI)J8>=7ypQ|7M53V2py}=*=FU24Luf-"
        "q$oyi~o56vI|z2hJNFXtctKj$C-zvmzTAMYRlKkpy_fA1gwzwaOb|L-"
        "6GKK~#9KmQ;A8v!8zn*kvJp8+8No&zBOp93KP4+J3qj|3qA3k4wnj|CwB2L>Sko(CZSp9diTz6T)yzXu@z{s$od{|6xez84_?zZW"
        "3@8zUhApCcgv3nd`{k0l`hA0{CHpC%yyy(S?58YdwD8z&(EJ0~FkdnX|Po+lvypC=&zzb7F8`zIj)|0f{;A1)yPpDrN)-"
        "!35lKQ<u%yfz^Ky*42LzcwKNIyWHzJ2xQ!zBeHNzc(QO9zG!eA3h-fk3}H>KW8BTpJyQezh@x;|7RfpA8#Q5zjq-"
        "3KZ79vkAooqpMxO)yn`VCy@MeDzk?wF|AQd_AB!OXpNk;?--{stzmp*VIin!}y`v!j`J*8K9jYM!-"
        "Krq~8>=AzAFCk%TdN@epQ|AN->V@29myd8-"
        "N_*U56vL}Pt73!J?9|+{pTS79qS<gAMYUmJnta@J?|j^Kkp#`U+*CReD5IueeWRvfA1jxzwaRc|L-"
        "9HKmQ>BfBzu>|NkKXz7HY*zYih+KQ1BwzAhpFzb+yGIxivsJ1-"
        "&tzAqvGzb_&HzHcG`zi%P{Kkp&{zwaUdz6T=!zXu}#y(S|7J0~Lmzb7LAA1)&RpDrT+A8#W7y@MkFAB!UZpNk^^J?|p`eeWXxKmQ"
        "{Dvq2;P`)wouw{9c=_iiKrzkDPByQ3rkx5Fd=uf-$)zvm<Xzwaaf|L-IKn*k*NmjWdKj|3$EpC%;$`zIv;pDrZ;-"
        "!3HpzcwWRk3}T_pG74AzeObg|3xJL_eUiFpG_qIzf~mw`DG;lb7v(0pJycizh@-"
        "?_h%&l|7Rrtzjq}7zk?+Jo{J>_pNk~`8>=M%pQ|MR7t19856vY2AMYgqKkp>~fA1v#zwadg|L-"
        "LLKmR2F|NkWbzb+;KzfC3pw{9i?zi%c0zwaghpDrf=pG_wKpNl5|KmR8Hn<^*(yFn-bw?ZfYn@K1Dmr5uAk4z{4yJIK-pKd4sziu"
        "c1|86J%zJ4eGzkVnHuYxE5kBTS&ufr$+zr!d1pUWr!zso29|H~)<zS}4OzuPDPz4|BsJNqaAzxyZvFa9V1p8_cWjs__Jj|M3K3nn"
        "Q5k0vPqpF=4CjYKH`3q>gak3}f}2SzCXo<}JFpGPSGzDFqlzegzm{zoYQ|3@hRzE>##zgH;$y=Ex@8)qp1J7*~XduJ&CpJyomzh@"
        "}``)4Tt|7R%xy>=-8J9jAnzjrABAATtS3xg>DkAo=yy~8O0FUKhW@5d<sAIm8KpUWu#-"
        "^(cgzE3IuzfURvziui3J8vogzi%o4zso8Bzeg(oySgj@yV)!NuiPvEzy2%$iv%qIn<gy)yCy9F`z9>_yEZKV`)4fxyMrwN`-"
        "3e2kA^J(uZArE?}jY^pNcI2--"
        ";~&yOS*dua+$UpPDTIpT{i#zsD^A@5e0w|Hmx=pUW)(zt1fI|IaM|zt=4Q{@*PC|KBYD{q8LQJMS$3d+#j(zwa#o|L-"
        "jTd;cu}|NkujyDlyOziuu7zltsZu8uAMuZ}JNE3Pg8udXftzsoKFE6pwdugxw1C(bSazRxZIzt1iJJMS(4zwa&pzt1lK|IaS~n<g"
        "*-yCyII`z9~|x;8KXyEZTYn?W!DmqIWA`)4o!pKdS!zjiPHhk`HwkAg4&pMo#|zk)CT|AH_8yMr(Q`-"
        "3n5kA^S+uZA!H?}jh{pNcR5zmhNju9h$Wua+<Xo|-TKpPDcLxuP%t`JylYyQ44w`=c-"
        "bE4DBIueLA%8@ez6pSmyrxxp|1`N1#%kHatkpTjT!zr!#9|HCi<t;8?@3&k)1E5$GXkHs(muf;F`>%}kt2gWb}C&n-"
        "U=f*GqpT{r&zsE2D@5e9z|Hm)@pUW@+zRxfKzt1oL{?9M~|IaW0ztb=PE7dRnuhlRBzSl4Szt=DTo!Bq{8`&@bpV=?~58N;S{@*Y"
        "F|KBhG`QtDEz2-0g?dC85{pK(L8|N?pJLfO}Yv(Wkd*?6!pXV?DzvnOj@8>W8`{ytK|K~6O{q8UTJMS<6d+#s+zwa;r|L-"
        "sWJNGaEzxOZzAO0`^KmITPfBrB4zy2@)|NbxldjBv0d;c&1{{Jul|Nk%mo(3@hp9V1i8zwOTn<g;;pC&N?o<}hNpGPqO8)q>9pJy"
        "=uoq{m{8-p<bpMx;~4~8)SkA^V-563Y8AIC8OKgTfuf5$NZpT{u(zsE5E{Kqi>{l_r?|Hm-"
        "^AI~uWU(YcBKi4q;zt=GUdFL?z{pT?N9quszUG6aeAMY^$U+*yhz6LS?zXmb@o(?hqpAIqrJ0>y!yCyOKza}yO8!j>cpDr>0zDF_"
        "uzeh3vy=F21J7+Qgzh^Q4JA*O+yMr<Szk@OWuZA)JABr*noQg64or*F5pNcX78;ddkpNld84~{Yb8LBb>ovJbb8>=z^pQ|zeKgTi"
        "vzsE8FpUW};AI~xXzRxlMzt1uN|Iac29quv!{q8aVAMY{%JMS_8d+#y;zwa^t|L-"
        "yY9|ki3p9V7k8V54~8wWE0o(D4kp9eDl8z(aWpC>Z_pGPwQ{l_x^AI~!YKi4w=zt=MW^TRX%>%}wx=f*Su`{y(Ozy34;|Nb-"
        "pn<g~?mqs-JkA^h>pT{)-"
        "zsEHI|Hm}|zt=SYyCyaOyG1qtw?;MqyMs0WuZA`NpNcjBzsEKJpUXA?zRxxQzt1)R|Iao6JMT6Cd+#;?zwb5x|L-"
        ";cp9VJopGP+Uzt=YavqCrk^FlZPn^-siyKXoD`))V@yLLDL`hGY7`+hh8i-"
        "I@+yTdpD`@=W@kH$Cvuf{k4@5VR)uhuvKpV~M8n*uoik48BFpGG+VzeYI#|3*0g`$stdpH4Xd-%dFIzg9T_`DQr)`)4@-`NKH?-"
        "O4!t8_PKWTgy2BpUXJ_-^)1w56(FNPtG|2y8=1@n+iGryF)qvzeYL$6G}P&mr6PSpGrCapH4aezD_y-zfL*;|4uppzFs;2zg{{3J"
        "8n7vyKXuFziv7JJAOI<zkWIZoys}@8_PNXpUXM`56(IO3kEv?j|Mvc8%H|;J4ZVJdq+C}pGP|YzehU&`$szf|3^CjA5J>}pH4dfK"
        "UO;czg9Z{J6AgZzgIf|A6`2EId(e$J9j$(zjr$T`~Extn~FUE+loB^`^P;1pUyo1zs@}X-"
        "_AV%|IR%Czur9n|K2?SyKX)Jn~FXFpUyr2zs^1Y|IR)DzurCon+87sy9Pf1`vyM%yB0qH`$s<jpH4pjzg9m08=5}=pPD}aJI_A=d"
        "(S@rzt2Aa|Ia@FJJ&w|zt=wiAKpIzKi)q8f8IX;zurFp|K2|Ud*43*|KC3VdHz2Dd;dQG|NlP#{{cV%?gc;q?*%{rz7aqGzY#zHt"
        "`$H4uN6Q5o*6&@pBX>^`yoI8{~<sC|06&EYb8Jc>m@({?<GJ0XC^=Z=O#b^?k7M1?<YV2{wF{H|0h5I{x3iP|1UrQyD>ljzcD}nz"
        "B51ozcWApFEl^^uQWgaDm6d=D>Xm>t~EdauQfmbCpJI;zBfPszc)YtA2>h&pEy7Oo;g4OpE*DP4m>~r4?I8s{y#tf|35$g_hUc+u"
        "XR8GpLsw4?}0!7=Yv21uaQ6i>7hUX<)T0UW1~O-=c7OX@1sBf|D!+v@25Zj|EoX%ud_e^zq3F9zPmsGzq>#H{<}Z`|GPi{<-"
        "tGz?d3oKXXiiwz4<@@{rNxuFa1COZ~Z_3@BKgk{wF~I|0h8JzBfStzc)bu{i8tuZ>K>3@25ckU#md?-"
        ">X3Yy|Y08FSkJeAG<*SzX3u3t_4B>uLVK?p9w+$xgkOTzav5btt3JKD<whzuO&hNCniDwz9&Kezb8TfohU*88!18nn<+v7pD98Bp"
        "DRKDzAr)mzb`@n{x3oR|1UxSooPY<7i&TQt${)SCxb!&4~aqmkBLG6y`w?^FQ-BP5351|AFDzDKdV9jf2%?OpQ}OuzpFw3{HsC${"
        "i{L%|Eod(F0VoWFRwxXZ?8fCKf6Kzzq>*JE$u=8ZS6t;odH7t4+TR2j|D>j4<|zaA16ZqKPN)~e<wo#pC>~Azb8Wg{3k;I{U<{J|"
        "0hEL9xp=xA1^}yJ~u-"
        "EKQ}`FzBfYvzc)hwZKp#39jikCJ+ngqFSkPgAG<>U`yoUC^CLt6>m@`0=O#n|yD>xnw=zTkuQWsepEyJS_d!Ge=S4&Sw^2j@@nJ*"
        "&_hUo=_h&=^|7}D7uXRKKzjZ_apLs+8zI{XhzkNgi{(VFM|9wON@BKso_h&@_@25oo-"
        ">XFcn<+*Bmq|tdzimbUzkNmkkBLSApQ}ayzpF+7|Eop-zq>{Nj|E2npC?BEzb8ik|0hQPzBfkzzc)t!H+M$>FSkbkAG=2Y?*K>u="
        "K@FouMkK8rV>a1rxHj2ju=P)j~GY*>mf)0r!q(Yk2pvGV?js&<3UIO=RrsS??Ffa|3OFq=R-"
        "&U??p%e|4B#y?oCJl?@dSmBT+~Ir%^}%uTe+<zfnj4u2o0?uT@9@2Uth|o>@o$pIJx%zF9~Bzgb8C{#i%>|5-"
        "=??p;U#?_Ed$<zh$xV`E4F=VM3!?_)>+^J7Q=|6@o1?`KE=|7S=5|7%D9?QBQ@?`=o`XKqLU{%=SC|8GbDuX9KMzjH_ct#n8LuXR"
        "WOCw52xzIR9fzjsIgpLs|Czj;Ui|9MCNw|Ynb_j*VGzI#Xjzk5gk{(DFO|9eOP4}3@fFMLP<Z+u7quY5=V?0iT7?R-"
        "c8?|euA?tMrA?|n!BW`0NjXMRWk{(ndS|9?mT?t@4G?}JDH?u$qO?~6zPu9HXruaigs?wd#e@0&;f@1sZn@2f}vud_%1?z>0;@4H"
        "9<=fg+<uh~cd@7YKI@8?JWzxzl4@B2sq|NBS)_d`hl??p)f-$_XTw^K;~uT@C^pIJ!&?`KH>|7S@6-"
        ")l(#|8GeEzjsLh{(ngT|9?pU?}JGIuaijt{p(2pZ|_L}Z~sXErvgd<j|fTtw?j$*uSH4#k4Z`ZpGispze!2}|4B*!_e)9uu1!h+u"
        "T4q-"
        "?@dYozgbEEzh_DS^=e80b8AWfpKD40ziUbW_iIW3|7%JBt!zpFuWd>ICvHjrzHdqZzi&za|8GhFzk5mmuY*beu8T?luZv0m?u$wQ"
        "?~6(Rud7M`@2g4x?a4|2C(B9zXUj?e{p(5qFYihKZ|_O~j{{2pp94z(zXMAE{{u?^?gvW%?*~f&o(oF=p9@O>z7tCTzY|LU?<Y$D"
        "pDRlMzcWh!^+QVl?L|ufXGco_ok>do7fVY34^2w|y-"
        "`a5H&aUhFI7tbuT@I`A6ZKPpIJ)){bx%6A8$(lKW|F_e{V|wzi&$b|8GkGFLz4-"
        "KX*$2zjsRjAA3sxKYvRAe}78=|9?vW?So4I4~t6xFOy3EuaipvJ^M=lefvuQZ~sdG<3UUS^J7c^w|Yzf_j*hKuY61Z?|e)E=YmWC"
        "=ZZ`Kr;<znkC;pVub4~#@0d&g=9)|Z=bB6a=ekS)=fg|@@5M|2@6AjAuhmQdW7$jqpV>?Ruh~ohzu8Ox=h;jE@7YWM|Jh6c?%hlP"
        "@7+uQ@8?Va|L05q|L;ryzxPZ4zxzx8@B2&u|NBe;@BK^wXZ}n8{{Kt>|Nl$?@6AmB@7+xR|L;uz|Nl(@r;1Jh=Za1Mugy*X@6ApC"
        "zwb@}|L;x!=LSyzj|@)$uM|%JpBPU7uT@U~pIJ`;zi&?f|8GwKzjsdn|9?*a?}twSpNmfbzl%=*|BFumuai#zzmrb@znf10|C>($"
        "zq?NW|GQ5Bz1dFy{n<|dFWpZ7Z{1G-@7+%TKmShvZ~spKfB#Pa|Nl<_|D#X<@25}z->Xmnzq3#P?d4DaXXj7=-X~E2-"
        "zQN3pQ};;pC?lQ^J7>5>!Vlz=fhY4@8?(mzx!AK|NB?~+ap;3&n8&_&qY}P-"
        ")C6>|7TeMzjs*x|94pc&x2V2zjs>z|L<J@|NmV8|NmbAyCGlzn<-"
        "!bk1SvSw_{)cuYq6ykBMLaucKf9zoTFPpQ~U1zpG#X|EpjCzPn%mzq?=nz4>4OFa2Nup8;V2js;-"
        "=j|E`>pCe%a3ngIyk0oIM2PR<vo+n`dpC@4ez9(S-zb9b;{wHAo|0iJpzBge2zc*n3y`y0OFQ;Ju@26n^AFE*ipQ~X2-"
        ">YE&zAs_`zb|3{zpG*Zzb9h=_h)4QpQ~j6yLo5;w|Zy*uY70#uexXeui0n-"
        "zx!wahXQE;yCZ1;`y*)pk0xmVuO?{#?<Q#gyEAD3uQq7_pE_v(w?k<Fk40$!uSID9??q_<pGj!|w^L~VuT^OPpIK=DpJ!<Rzh`Lx"
        "?`LTM|7U3cpKECV-)m_Azi(*(|8HpkzjtW>{(orz|9@!!kArCduY+j-"
        "?}KRouajv2{p)D}FYjppZ|`XUzba|~uP$l;ze#EUu1#tHuT5$IziVm$t!!!lD{X23uWf1ozi(;)u8V2_uZwB`E30Y%ud8YRzi(>*"
        "|8Hvm`>SmL@4jsSugz@$@6Bxh@7-"
        "+xzwd1T|L<)8|Nm_Ot1NB+r;2U>udZ$Yugz`%zwd4Uhk|ebyQ6Rb`=f9GueNXipSo}WkHv5Ruf=cx@5OKcuhnn>pV@E#pXYD@zvp"
        "lO@8@s;|L1T3zwdAW|L<@BzxQwe{{L_Q|Nn3RpC)ktpJ#CZpM!A#{pWE2AMbGhU+-"
        "}Mzb0}3pDuC$zh`m)zk_lBpNnz;ovLyG8>?~vpQ~~Joyl?l56yA_AMbJiKksq?fA4YtzwdGY|L<}DKmT$7o(FRPp9gaQ8z*xBpC@"
        "wwzwdSc|L=AH@BVlI`)7Fo@5gxnpUZgw-"
        "^+Obn@M^Amr8m7zixT}zkYfEkBWK#pUZjxzsq_6|I2y+zuS5Mj|O`HpGSKDzejrj|3`ZOzE^tyzgK$zJ9m2kzju28yEcCSua<uRp"
        "PGLFzt4XF|IdE_zt?{N|KEQAd;fm`|Nnmg{wII{|0jR|zBhmXzc+vY_h*0r-)(>Zzjc5B|D%8a@27wO-"
        ">ZNCzq5b<_2Ym5?d5;~XXk(b-Y0<o-zR|p-DQCQS7(6$-"
        "J^j3Pp5$Zz9)hJzbAqKy=8&`H)nzXA8mpFpKXEwy`zEvFQ<Y4AFF}@pR0lZA18wVpC^L=`z3?`_a=k@-"
        "z<axzchpZx;2CVyETLWwl;(Sw>E?To;-vApFD&B_eF#NwpD}xw^f7y_h*Cv-"
        "))2dGj)Ujw{?U7zjcHF7kq>O^P_|S>!pMM=f#8o_veHFzx{*&|NVpj+a-kn*CvGk*F}W@*Mo%s&xM5m-"
        "=~ED|EGljzqf?||F?wzyCsGIw<d-"
        "FpDcy|w?&2kpKXQ!w}XZNuZ4yHpNWP5zo&)(pR0xdzORM=zpsV>{;!4r|F4Ds{q2STH}8f3ckhM(p9O~ipC^X^{ilZjAFqc1U$2J"
        "%KevYfzqf|~|3QcV_d|#P??s3J-${r7zfp()wo`}zw^N7!u2qNtuT_Wuo>_<hpIL|i^<szsb7P1A^J9nr_hX0v|6_;%|7VB*-"
        ")o2f{%?o?|8Ix@wQ`66GjoUlw{wU9zjKHHuXTt3zITWKzjufLop^`<8+nKTpLvJ?7kY>Q4}6FK{(p!7|9^-"
        "8@1uwSud|2%@8^gB+arkp&nAfg*F%W_&qav<-"
        ")D&c|7VE+zjuiM|96Q1&x45ow?m2muSJRgpGk@Uzh{a7pKFQ$zHf>Ezi)~F{%?u^|8I%_p96~k{b!2+A8(5QUvG;5KX;1&zjuoO^"
        "FfRNvr&uyr&NppmspGd^J9zv_il^;yLF5Jw|0yGpL~n}zkG}U|9p%9_I`{2_kN53`=g8iyR(b{ueOW;pSp|y_rr_;@5PJ&x6_OOu"
        "honIpV^E6@8^sF|L2SV|L=?dzxRv)@BNGb{{M^s|No2t|L=_e|No5uw{DIA_il~=zweF!|L=|f`zMb8pDvF8-"
        "!6{;zc!Bm_eYNapG}Vd-%XDIzg3R_zju!SpNo$G-;0j`zmtyuKmU&afB%mF|NoBw-$jrBo>h<lpH+|m-)E2jopg`@pLLJ`7j}>U-"
        "h+?;--D0<o|BLOpOcUP-=mNKpR<qv-NBFmSHqA1*TawiPsNY`&&7}cozaj07t@dc57m$W-Q$n|Pv?*TU+0hjf9H?@-"
        "{+73{pXMX|L2eZU+<6rANP;|KlhLTfA^38zxR*;|M!ppUjL8)U;mH*pGA@YpJ$Q)pM#PB{pXSZAMcU?U+<CtKlhRVzxR>=msFGh*"
        "MgJ)&xDi!my(nKkCc=E*Ta+m&&8Ag-^G*w|HYI5_s5g~-_4W&pVgEAztxlg|J9TL-"
        "rbY{-`$h|_2!fSbLW%*-{+J7_ve%V|L2qdzxR{?|M!#t-TagQ-~E&TSN@a$_s5n1pUsv4-_4c)ztxrizxS2^pNE$K--nj~@8_5R-"
        "}{&V-)ETs-*=e+pKYK3zoVc4pR1q%o+qIIpC_RJ7iXaW52v93zx|{DmnNkEmqn!jkA<ZGpQoh&zo(@D|EHw@zqh3Tzx${Fk0z-"
        "Ak432fpJ%B6zh|ic|7WQHzjvtskAtZIzHh1kzi+AlzwfO8|L?5;|NpH3w{ETgudc2Dug$IizwfR9kHxS6pXaauzvr+3|L3p(zxS{"
        "JAMdgNpRTq5pUt)apKiJUpUb)cpGUg@zt_J2{~^Et_andn-"
        "zmTVzcIi7wlly0w==*1o;kn(pE<w)*CW9I&n3YCw<E#;pDDrs^C83lvoXW~mpH@#_ie-gw{^q-"
        "_I<<v_kF|ww{6A%_ie@i_b0~ypDo7#-"
        "z~=gzct4I_hZNaw{yq<uXV@(pLxgt@1w{7ud~Pi@BPdG+ab^Zn=#M;mom@*k2KH#*Fn$#mr>9F*JIEC_h--"
        "m-)+zUpLNgxzje?6|8>v+-hI#j-+j;k&w<bYkCD&-&!f-)-=oj~|D(_V->c97pR>>azq8N)|Fh5l-n-BM-@DKN-zU)k-Z#+z-"
        "#5_!_h-@opKa0r-)+(W@2AoLpR3XU->cF9zq8T+pC{7*-zU=m*L>6f^P|)N>!s8H+qu*L*SgdI&%D$C*V)tn_vh3Azx~tz-"
        "~H48|NYbe+a=Wi*Cy2f*EZDv*G1I;*HzU3zqi)_|F_ow^JCZm*Lv6h&wSVb@8{S6-}~4A*F)I=&qdh)&sEs~-)GqX|7Y0%zjxUH-"
        "*?#n|99B{&x6?j&y(2zzjxaJ|99H}|L@%Z|Nq?p|Nq|rk0s#%w{7MCpKbC0pR4i!pC|JGzjylp|Ns90zX1RNwgUhGw*vqHo(TW}p"
        "9uf~J0So8xgh`nyCDDpzaantGa~>2w<7=nzaszvz9#?yzb60z8z}$*pD6$V7b*Y&mnr}Oo+|(WpDO?X4=exyk1PNIzApd)zb^m*{"
        "x1Ll|1SUmw?O~_mq`Etw_^YSpKSmEzij{k|7`#PzI^}zzkL7!zoP&FpQ``?p8){@j|Bk%pCbVQjU)j93nc*ok0k*Co+kkTpC<tUz"
        "b63!|0e+fzBd5@zc&E^2Sot^y=4Ib{bd0G7iR$hH)jC>cV__s_h$hCy>$TrH+KO6AAJD<2ZI3ty`upE{i6W^52pbEAFBZYU#kHDp"
        "Q`}@->U%uy|V!UAG-kozApj+zb^s-"
        "KWzd5zik2mHg5s}H*W#~KPLkLzb69$9xnp{A1?y|9c=>v9jgNYw*UkIvjGGFmk0y_u^<EivmpclyCDPtyCnnxw<ZJumnsASk1PZM"
        "pDY9czbpg+|11On`Yi+j`z-"
        "_kwk`w#w=M($_AUeg_bvnhzB~j0zdQs1w?PB}w?za2mq`QxwoL>9w@m~A_Duu<_e}%=w_^kWGi?L`b8Q3xpKSyIw`~Lgzik8o_iY"
        "3L|7`>TH+%#Ew|oQvzI_A%zkLJ&zx@OOhXe%yyCnqy`y~YdmnH=PyEO#?w>AX<pF9Ntmqi5uw?zd3_eBK(w^aoJ_h$tGw}S-"
        "%_k#rikA(#RpNRzl--!hQx03|{pP2;#pQi-@zo!KO|EC23pQ{A{->U@yzpn)W|E~oBzqbVe{=WqQ|GxzR{p|$-"
        "H}3@jckcxOcmD+ezbpm;wk`$%w=M<&woL{Bw@n5CGi?R|w`~RizikEqzOM!Wzpn-XH}3`kzXb;Yo(%^9pA82Azb6L)oh%0d8!ZO`"
        "pDhOg7cK_@7flBN7mEi04~+)_AFl@iKd%P?f3F7tzpn=Y|E~uDKfeb7J^cp(yCVnzuO<iqpDG9ezd;BAw?ha4uSEy}pGgP-xnT$a"
        "wPFYXGh+w=w_^wazhejizh?*mpKAyKzHbNtzi$Wu{%;5Y|8EEZu7d~xuY(8yE29VjucHV7zxxOQk0uELk3|UqpJxdHzh?;n|7QsS"
        "zjp}%kAn#TzHbTvzi$cwFYgKgA8!i*vq202`)v#Xw{8pp_ihXUzkCb<tAPvwr-BRtyQ2&N`>PBAudWOM@2(61zq$+ox5Eqpuf+@j"
        "_sa|cugwer@68MWzu61{zvm1AzwZnI|L+U|zxxaUzwZqJ|L+X}|NjjEw{8vrudWUOugwktzwZtKpDqsppG^+|pNkIxKmQK_p8ya6"
        "mjVz0j|30_n;{SZza|g?o-PmppDqvql|T>y6G0FGmq8E#pFt1-k3|pxpG6P>zeNxM|3wf1_D2u__eT%`o=p$|pG^<}-c1kz-"
        "%St!zEuzbzf}+cpJNaK^=1$Ob7v3%pJxyOzh@8u_h%3R|7Q>Zooo;R8*LB)pKTBU-"
        ")#^97j6&%y>t)(J9Q8NyLAu&zjY7+H+B#Kw{{Q#zIPA-zjqJ;AAAr2pL`GjkAV;Y2Z9g*hk_6Rj)M>ZkAn~ao`VnppMwwqzJm|}z"
        "k?6~{(}$!|AP<#o{JCxpNkLyzLO9EzmpIFJEIT*kE0L)pQ8`~yQ2^RzoQTV|DzBAovIK48><ijpQ{i7->VP-"
        "53Udazq1eloxu<R7sC(%x5E$t_rnkY55*7xkHruHuf-4n@5K-Sx6=>-"
        "uhkF%pV<%r59bg8ALkGOKj#nuf9DVZpXU$(zvmDE@8=K!{O1q>{pSz?|K|_^AMX$WzwZzM|L+h1Klcy;zxNOU{{IjG|NjsHo(B;D"
        "p9c{EpC%Cj8z&I~pC=Ik-zO0PpG6S?pJx#PpMwzr{pS$@AMX(XU+)nCza|m^pDq#szeN%OpG^`0zh@EwpKTHWzk?D1o{JIzpNkR!"
        "ovIQ68><olpQ{o953Ujcoyigb7t0a>56uz*AMX+YKkpI&fA10jzwZ(O|L+n3KmQT|o(B^Fp9d2GpC=Om7e^BT4~G*0J@*p<n=BLo"
        "^F<T^mrN7^*Gv=vw^S4XyLA)+w{{c(pL`SnyMYt|hk_IVmx2@lw}KP__kt7w@`Drs^Me!tkAxHfuY?o<=Y|vkn~4+wmx>etkBk%n"
        "yO9(Dw~`bAuap!4pO_Q@yQ35V^P?02>!lO{pRN=EzpfMk|E?4PzP=OzzrGX!@xc@Ux5E?x_rnwckHr)LpT!gbzr_>*|HTvm_s0|g"
        "pUo5jzs(c@-^~;O|IHKux6>2>ztt20pV<@vzTFf7zugo8{@oM-|J@V;_2v`-bLSKRpXU?-"
        "zvmPI_vaJ=|K}6|zwZ<Q|L+t5zxNaYJN*;^zx@;e|NRsJH~tg>cm5Os_x=<C{{IvK|Nj&Lp9B>FmIf68mj)F9+a(nN6DAb_mnIbf"
        "pC%On*CrJK6GasPmqir;pG6e`*F_ZppJx>T`==EF_s10hpUo8k-^~>Pn~4?ymx>kvkBk-ppRN`GzpfSm|E?ARzrGd$pUoBlzs(i_"
        "|IHQwzuguAzwZ_S|L+z7mj)LBpNAI#zlRqA|A!X=zLysPzn2#Qzqc0wz10^1H`f;dAKe!Ln<^LqyFnNMw?Y^Jmr57`k4zW=yJHvu"
        "^J5qRpKcfdzit=-|85uozJ3@1zkV12zrz>-"
        "pUW5l@8=i+p8^>Hj|Le5+annPpF<e|*FzZrjYJs%3q=_Lk3|^)&qWyl2SynIo<|u0pGO%1zegDX|3?`CzE>FmzgHOny=EB!{bm^f"
        "8)q2-J7*aIduJH|pJy2Xzh@Z%-)9*C`)3&e|7RHiy>=M^J9ilYzjqk{|92SyAAT7D3xgQ}kAoQj&x08OpUW8m-"
        "^&>Rzit`<zegJZzjqq}yL=o0zy2Hniv%43n<gCryEYvGyG0!V`$ZiAmqr}{w?-WS_eLE7yHy<lw^khipIjXQ`)3^iyMrA8`-"
        "2?;kA@uqpNbs;--;apyOSLOpPC&3pT`{mzsDT`|HmBxpUWKq-"
        "^(2Vzt0^3|IZx(zt<fB{@)z||KA+}JMSF<d+!|qzwaFZ|L+|Ed;c8)|Nk8Uzt0~5|IZ%*|NkEWzD*zjzfB+ky=))>zil7^H*O#Sw"
        "{9Q-"
        "zHcA_zi%J`Kkpy`zwaOcz6T)zzXu@!zb7F9KSdz{yhR}ay+t7bzeOPdH%B1>A59?vpG_eFy=5T*HD)0JH)kOMKW8BUzh@x<A8#Q6"
        "zk?wGo{J#?pNk;@y`v!kAFCk&pQ|AO7t0|556vL~AMYUnJnta^J?|j_Kkp#{fA1jyzwaRd|L-"
        "9IKmQ>CJ?|p{w@f4fw{9c>zs)28zwaagzXT-#w+1BvpA01dyCo$7wL~QWGeso<w?!oZzeObhpG_qJzh@-"
        "@w}T}CpNS;_mx?6;kBlV&zK<mVzmFvWzo#VupQ|MSzpo_$|F0zhKg}fppUou!zs)59|IH-"
        "<H_s&jzuhGP{p}?IHSQ$=H}53@Kkp?0ckd+uzwadh|L-LMzK<sXzmF#Yzpp0&H_s;lzh@}{zwa#p|L-"
        "jUyQ44xx5F?2uf;F{zvnOkzwa;s|L-sXpC&N@pG7eNpJy=vpMx<0{pT?OAMY^%U+*yizwa^u`=>Pl_s2B>pUpJ^-"
        "_11vzpgd`zs)uQzwb5y`)4@;pUXJ`-"
        "^)1xziv7KzehU(zt2Ab|Ia@Gzac;Yw<ACSuO&bMpD92Ak0n6?vmrzQw{1iL_iaQ0w{1oNudPM_pDjlLt071Mr$I;ow_`{F_iIQ2u"
        "Wd*H?`=o{zj;UjucJr-ud7G_@2f}wuWd>Jud7M{pDRlNzq?NXn;}pEmqAbg_h(Q6pKVY9-"
        ")&F<zjaUnkAYADkE2ilpQBI#zoSqA|D#X=@25}!pQ}&-->Xmozq3#Q_2W<h?d4DbXXj7>o+nWOpC?fP-X~E3-"
        "zQN4pKVeBpQ};<pC?lR^P^M&>!nly=fzY3_vcgrzx`AJ|NT?}+a*;2mnKyK*Ctf~mqk?p*F{wUzqeNb^J7>6=fhY5@8?(nzx!AL|"
        "NB@0k0x0Gk40GlpJ!PCzh_wi|7TeNzjs*ykAqnOzjs>!zwccE|L<J^|NmV9|NmbBzinUvzpG#Yz9(S;zb9b<y=7qmH)ml1y`y0PF"
        "Q;JvAFE*jpQ~X3yCr1-"
        "w<cu)w?$<Ew}WK?uZ3j+pNVAwzo%sZpQ~j7zprHh|F2~MH}7QuzprNjw?k<GuSIDApGj!}zh`LypKECWzi(*)|8HpluY+j;{p)D~"
        "FYjpqZ|`XVzi(>+_seYougz@%@6Bxizwd1U|L<)9pCNz&k0pQspCy0+za@YH|0RF{_9uV=_a}e>o-"
        "Kd@pDlm^zBPaWzcqjXw{?I4x1)do_oILTkEMVCucd$i@1=kNueE>ypSgempCy3-za@eJpDls`ovDHW7psB+53Pa$7bk-"
        "O^Cg4<mn?(<w={$Sw{?U8_x*$c_osycpRI)f->roKmx+b}pRI-gzpaJ=|E-"
        "1rzrBV5mj#CbH@AlYAH9bGn<0n+yCH}H`yq${^CO4>>m`T*=O%~&n<<C^mnw(>k1U7*yD^9Xw=#$UuQZ4OpE!sChe3z|mqCaDw?T"
        "*j_d$pO=S7GCmq~~Lw^4`z@nMJow_}I__hX0w_h*O!pKXW%zio&C|80l?uXTt4zjcTKpLvJ@zI})RzkP@S{(Xo6|9yx7kAa8*uYr"
        "gG?}3N`=7Wd<=Yxm=kBNu@uaSrW>7j@LW21-xkE4hIpQDHYucL?ozoUo&=c9-"
        "L@1uwT|D%Wj@27|XpR0%gzpID=|Eq`rud|2&zq5z|zPpG4zq^P5{=0|)|GS6*@BN4Y_h*R#@280YpR0)h-"
        ">ZoMn<<I`mr05Nzio;EzkP}UkBN!_pR0-izpIJ?|Er1tzq^V7j|GbXpC^j}zbA_U|0jz9zBh{jzc-"
        "5kH+PExFSm;UAG?bIw|tBN_k4^2<AIC;^P`Lb>!pkVySa=3`?-"
        "t(x4Mi0_qvP$ue^)_@4Sow=f#Wxx7myV_t}gA_vefOzx|8>@BNGc|NV>sw>FOfw^fe;ua%DhpP7#Vzpsx0|F4e$zqgM8|G$p`cmI"
        "z8mnM(_mqm~PpMj78kA;u{pQDfgjiitP3#E_&kEM_SpQn%kzo(D^|EG`vzPFG8zqgP92gQ&9z2%Sr{pFAW7w3=xH|LN6cju4+_ve"
        "rSz4ed*H}{YMAN`O4pQn)l-=~oQzo(J`hlG>?yQP!?`=yityS0=7x3-i4pS+X-"
        "m&KF;x5bnJ_r;U}x7CyZ_ve%WyLFfWw|1BTpM01Bhk}>^yQ7!^`=givyR(=9ueO*0pSqX<x5JnL_rsV0kHwe)uf>=F@5Pt_x6_yb"
        "uhp0VpV^oJpXZnXzvq|%@8_5S|L2$izwej<|L>RqzxS8{{{NT(|Noc)pC*|B-zJ#>pEj8RpGBDg-$j`LpH-OwpJ$l?-)ETtpM#kJ"
        "--DR}pOcvZzwep>|L>Xs_x_v#`=^}&-@csz_s5+9pUs^C-_4x?-`$-"
        "7yCt9jw<e$gpDdsOw?&`<pKYK4zk#3uwu7Jnw}YSouZ5ripNXIWxuKu|wW6Q_GozpZx1*o|zoVc5t)!p<E2W?Tuce>?zo(!9pR1q"
        "&zOSGGzptPH{;!|`|F56{wZWhPC&i!vz2%?*H|L-M{q3LuH}9YUckiG9KmDKqzx|*Ao&})+p9P@-"
        "8zrFupCzFI7bc+rmnNYBo+qIJpC_RKmqnogkA<NDKc}GqpQoV#zo(%A|EHk=AFrVSzqg?Q9qpk3zOSMIzptVJH}9eWAFrbUvw@@m"
        "r-"
        "Y;dyQQQ7`>mt_x2~iC_pYP?zr3UYx5cCZx6Pyh_sygMzx|{EmjtB&mnNkFmqn!kzlEg%pN*vfzo(@Eovft+8?B`QpRJ_<7tN&sx2"
        "~oEx6P&jpN*#hvq7i<w{EBb_im^GzkH|xyQ8Q9x5KCbuf?bVzvrj{zwf94|L>>)n*pf-mjbB)j|8a!k0z-"
        "BpC+jRzb2^x|0byc`zNUZpDw8Z-!7>Ezc#4>k432gpGBzwzeTA5|3#?*_eZG#pG~O&-"
        "%Y6jzg4LL`DLjA^=7F7b7!dmpJ%B7zh|id_h+dA|7WQIzjvttkAtZJpM$9Zzk{g(|AVOko{OmgpNpvhzmur}@29B&pR1_>oyn;I7"
        "t5&u56!6oAMdFFKkumlfA6UQzwfC5|L>^*KmVx#|Np50zfGzEy=<xhzip}kw{EHdzi+AmzpJVNzwfF6pDwEbpG~U)pNp#jKmV%%^"
        "CqnU^F^%z^MkDcn~ALf+lj3Kmx`?c*NUwHkBqGW`=_k|_s6XPpUtfSzs;=y|IMudzum0?|J|(tzwfO9|L?5<|NpH4w@j`9zpkzUz"
        "s;@zzwfRAzum6^mx8bXkA$!RkHxS7pT)2Nzs0Zt|HZHY_s6gSpUtoVztyk-"
        "_2#evbLX%DpXaavzvr+4_vf$y|L3p)zxS{Ko`<mkpNFvlpQo__7ss&yzK5~_zlX8`zo)VRy~VNtH^;I8AI-"
        "7>pUtuXAMdgOpNF#n^To6Qmxi?gw}!R>pNzHvpUt)bzwf#M|L?j1mm$Cbw;{j*_aVRmmnpyjw=uv0mnp&lw>8HB=cC90w{_3~hk?"
        ")mx1-Pj_oL7OkEPH7x3kazpSjQhpC!=&-zCujpEc0|_x;oX_h;Dw-+kEupR3sc->caH-@DlXvmxLCw{747_if+-x1-"
        "<zuchDtmjU4ck0s#&pC#b|za`-"
        "T|0Ur8_b1^2pDp15zct|j7pvg`53S(=zb)bcw{7A9pDp77^Cjg0mx<*8pRMHqzpdo~|E=W#zrE!FzrE)H_h;z=@2BYjpR4HszisL"
        "PzpLs2^P}(q>!t7k=f&^=_vi2dzy0t5|NZa*mnQK6mqqabkA?98pQrHwzo+p5|EKW*zqj!LyCw1gw<hudw?*;+w}bKlpNaATzo+s"
        "6pR4i#zOV8DzpwHE|F7}^p9S*)pC|JHzqj)N`>pl?x32a9x6Sqe_s#YJzwh}0|L^$$|Nr>`w{H3Yzwi11|L^(%_ec8ypH2G#zg7D"
        "IzjylqpNsnezmxj`|Nr{|zuo@<|K0xq|Ns91{sRC4{{sL5-U|Q%-wOZ&z7qffzY_og|04hb-YWnC-zxwDzB2#<zcT;=|3Lr(_d@^"
        "z-$?)hzfk}Jwo?ECw^INDo>>3_pIHC`^<n@5b7KGk^J4%4_hSG8|6>3G|7QRK-)jH@{%-"
        "&R|8D>SwQ>LgGjjj}w{rjjzjFWrzIOluzjpuvop=BOpLqZR7kU5!4}1Uu{(k@h|9=1i{o?=vZ|494@8<vlz4HJ9FZTcfANv3T-"
        "U9&w-va>xo)ZBApA!KB-y;D6pECgh-9Z5YS3>~;*FymUPelO&&qV<OolyY-7gGTO4^;sI-D3d)PiFxFUuOXVe`f&#-"
        ")8{={AU3I{bvCJ|7QULUvB{dA9n!)KX(BFe|G@_zjpxw|91fbUVi}sUw;7tPlEvh&w~L150e1`UF!h?UHbt7z5@aRzXJjSo(lp3p"
        "9=y4zas(yo+|<ZpDO|ay+Hy3H$wsfw?hH~A4viNpGg7&7E1yG7fS*H4ow0A4^09By<-"
        "9bKW730zh?ph6>0(k7i$6nA8P^vpKAgF4Qv7e4{ZVh9&Z8yA8!HzK5qg7KW_p8es2N-e{TW;zHb5ozi$Ep{%-"
        ";T|8D{UK7RrNKYs!O9qR%D9|Hpdp92E|4hI7Q4+jGR4<`cx4MhV29cKdqJ!b;~eP;s#{bvILA8!K!UvC2fJa+>EJ$C~FKX(HHzjp"
        "%y{{RF6-v|T()(Qjy*9rsz&I|+s&kO_tzYqiho)`oIpBMxJ`ym7Z^CJWT+bIMB*D3@8&nyH2yD<a;w=x6*pEv{p_dx^#|3L%-"
        "_d^5%|3w4>_D2K)_eTT**GU8d-$?`l-c1Ao-"
        "%SJpw^0NFzflANwo?QGw^IZHzEuPQzf}YRo>>F}pIHO~@nHl4b7KSo^J4@8_hSSC|6>FKb7uqs_h$qG|7QdO-)jT{-"
        ")#f}|7`>US8fCX{%-"
        "^V|8E2WGjjw2w{rvnzjFivzjXuxH+BR9w{`>qzIOxyzjp)zpLqlV7kUH&4}1gyAAAG?pL_%YzI_A&zkLJ({(S@j|9u1k{(l4l|9="
        "Dm_rnAN@5KZHx6=dyuhj$spV<Tg@8<*p|K|h(|L+6>zxM<J{{I95|NjI6*8&9s&jbYmml6d6j}!$0*FyyY&qW0S-$exi|3w7?-"
        "%SMqpH&3{zf}bS|5XJ7-dzO(-(3X)-)98^_h$tH|7QgPzjp-!|91rf-+cuF&w~X5--87L|APer--`tTpOXawzmo+5|C0p*-kSvi-"
        "<t&j->U@z-@63@^}_`M-"
        "N^+4SIY$gPt64aSK9>wPu&Fq{pSS&U+)D1fA0kX|L+9?KmP>+U;hOHfByvn|NjL7p9ls5mI?*}mkI^~jtm9@j|>I^mnsGVk1PfPw"
        "?hU3zeNTDmq`W!pGgJ+o=pY<pG^h=zh?#lpKAsJooogIpKS&LzikEr|7`{W7j6auzHbHszi$Qt{%-"
        "~X|8E8YzkLP*zk>z>o{I(opNj?ppQ{D}oyi6Q7t00$56uPwAMXYNKko(tfA0nYzwZVD|L+C@KmP^-"
        "p92R1jRXe*j|B$;2L=ZMo(Bg4p9cp5z6S>azXt~b{s#vF{|5&Gz841qzZVArpC<<bzb6L*|0f3mzc&X0y+sEC{Y3`?7e@yIA58}W"
        "Urh%BpG^k>-"
        "%SSsKUD_;yj2GRy;TPSzf}hUA6*9m{bvUPA8!W&UvCEjy>$lyH+KgDKX(TLzjp@$y@Lk={euSr4~GW=ABzV9UyBC<pNj_q--"
        "`zVKa&Rnypsn4y^{w5zmo?7ADagPy|V`bAG-$vHPZ(I9oYv0J?{qseeVYXJ@*F!KmP{;eE$ameg6jnfBy#p|NjR9|6>RO?`H@C-"
        ")jg0zjFuzpKA&N^J5GG>!S<;=feyF@8=8xzxxaV|N9IAzjqG;+anMH&n6H8pE3{v-"
        "$4)p*Fz8j&qWXdpHUD3*<la@)nX6=Q)3VU*JBU@-(wI0-)9g4|7Q>apK}lbzIPA;zjqJ<{&x@p|921q&VvvF&w~&GOQR41&!Z3m-"
        "Qy4fPv;N<@8=K#-}?{(-)9j5-**uLk0ufVk3|v!pJx&Rzh@Ex|7Q{czjqP>kAo5dz4H<RFZU7xA9oW1(?JvhyLA)-"
        "`*joow{{c)_jVKlpL`So-+UAT%YhUE$AT0B+oKc$`=b;ByR#Gm`?C}RueKBd@3s^IpSlzR-"
        "?|h6*TWP7_rnwd&&3o1x6>2?_tO*tpV<@w-`Nxb-{%wp|K}6}|L+t6zxNaZ|MwIE-}@8-{{IvL|Nj&M-zF6TpEeZ&-!>Hj-"
        "$fMypH&qC-&GX?-)9v9-"
        "**)PyR#Mox6>8^uhkX;zwZ_T|L+z8zxNgb|Nj;OpEef)pH&wEpOY5?U;h^Z%Rv|d$3hqa+hZ64`(qdayK@)<`*RoqpL!Sq-"
        "+CAV&%+o3-$NM!pHmqE-%}X^yK@=>pHmwG`)3^j-+mne-^(2W-`gDm-`gJoyCWb1pDG{%zd;}Zw?iNTpGhDBxnUpzwPGLwGh-kEw"
        "__jzzhfW*zh@u<pKBljzHcA`zi%J{{%;@x|8F1yz2hJPFXtcvo&zBQp93KRogyIu8zUhCpCcgxok1Z27egTe4@DsYk3}H@4`(3)A"
        "7>!~KW8BVe`g^ApJyQgzh@x={AVEo{bwNp|7RfrA8#Q7UvD7-KX)Mlzjq-"
        "54}&2BkAoos9qS<iUF#tNzHcG|zi%P}A8#W9vq2;R`)woww{9c?_iiKtzkDPDyQ3rmx5Fd?uf-$+zvm<Zzwaah|L-"
        "IMn*k*PmjWdMj|3$GpC%;&`zIv=pDrZ=-!3HrzcwWTk3}T{pG74CzeObi|3xJN_eUiHpG_qK-"
        "%TX~zf~my`DG;n^=2gkb7v(2pJyckzh@-^_h%&n|7Rrvzjq}9kAo!wpMxa=zk?+L|AQq0o{J>{pNk~|-isvy--{&zzmp{b`J*KQ-"
        "Kr%58>=M(TdO4kpQ|MT->W48^}{6s-N_{a7t19ASIZ>=56vY4Pt7F){pTeDAMYgsKkp?1U+*OXfA1v%zwadi|L-"
        "LNKmR2HfBz){|NkWdzAh#Lzb+;MzD*_qzfC3rJ8dQczilQ0H*O{Zw{9i^zHcT1zi%c2zwagjpDrf?pG_wMpNl5~KmR8JyJIK<ufr"
        "$;pF=4E`)4fz@5e0ypUW)*-^(omziuu9zsoKHn?W!FmqIWC`)4o$pKdS$-"
        ")=AhzjiPJkAg4)kHatmpTjT$zr!#B|HCi>@5e9#pUW@;-^(xpztb=R`QtDG?dC87Yv(Wm@8>WAo<}hPpGPqQ-"
        "bXP4-$yY5-DWWY8)q>BTW2u>pJy=w-)Aub-"
        "NP{g563YAPscF=zDF_wzeh3xy=F23J7+Qizh^Q6A8s-NpKdY&pUW}=pGPwS^TRX(>%}wz=f*Sw`{y(Qzy34=|Nb-"
        "rn<g~^+a@&v+eI}3mqs-L*G4r0+k-U%kA^h@&xSPupT{)<zsEHK-^Voq|Hm}~zt=Sa|JOAFyCyaQyG1qvw?;MspG-CapKdk+yMs0"
        "YuZA`PpNcjDzsEKLpUXA^zRxxSzt1)T{?9f7|Iao8JMT6Ed+#;^zwb5z|L-"
        ";ep9VJqpGP+Wzt=Yc+e0}5k48BH&qg@{yF)qxpGrCcyKX)L`))o0`$s<lpH4pl-%dXQzg9m2|06&G?k7M3?<YV4-YY-?-"
        "zz`@zB51qzcWAr_hUc;w{t)OuXR8IpLsw6@1sBhud_e`-y=Z+pEE%Mzav5do-"
        "0BEpDRKFooPY>7i&TS4{bsM5351~4<|zc`yoUE^CLt8>m@`2=O#n~+bKi>*D6E;&n!d&yD>xpw=zTmuQWsgpEyJU_d!Gg=S4&U*G"
        "WVIw^2j_@nJ*)_hUo?_h&=`-)%$!|7}D9w{t`SuXRKMzjZ_cpLs+AzI{XjzkNgk{(VFO|9wOP@BKsq_h&@{-+e^_@25oq->XFe-"
        "@8Qun<+*DmnudAk1R$4mq|tfpKV40zimbW|7}JBzkNmmkBLSCpQ}a!zpF+9|Eop<zq>{Pj|E2ppC?BGzb8im|0hQRzBfk#zc)t$y"
        ">&+dH+M$@y|YIGFSkbmAG=2a??Ffc=R-&W&q+uEuTe+><zh$zV`E4H=VM3$?_)>;|6@o3?`KE?-"
        ")l$$|7%DBuX9KOzjH_ezI#Xlzk5gm{(DFQ|9eOR@B2ss?`KH@-)l(%-"
        "+M^{k4Z`bpKD42ziUbY|7%JDzk5moj{{2ry>m+fFLz4<AA3sz<3UUU^J7c`w|Yzh_j*hMuY61b?|e)G=fg|_uh~oj@7YWO@8?Vcz"
        "xzxA@B2&w|NBe=w^L67uT@V1pIJ`=zi&?h|8GwMzjsdp|9?*cuai##Z~spM*JDru&!bQRw_{)eucKfBpCe%c_h)4S@26z~pQ~j8-"
        ">YQ;zinm$?`LTOpKECX-)m_CziVm&@8@s=pJ#Cb-)C_Gzh`m+zwdSe|L=AJ-vNLE&IN!1&jo-2o)LfopAmopTOoh~*&%=e+aZ7g-"
        "ywhk-y?tmOC^8;&n18YM<##*-Y0+p-zR_q{wII}|0jR~8!><an=ya_pD};}o-"
        "=>~pEH004>W)Rk2HV+zBhmZzc+va{x^UE|2KdF*JFSJ&w+pfkCA`^&!d0>-=ly6|D%8c@27wQ->ZNEpR<4hzq5b>|FeJs-n)PT-"
        "@AYU?d5<1XXk(d-T8n5PyK)b-Y0<q-zR|r-Zy~)-#38*-J^j5Pp5$bPq%>rp8<jbjs=1Oj|GAPpCf_-"
        "3nhXAk0pWv2PT37o+p9=pC^I>z9)hLzbAqM{wIP0|0jY1zBhsbzc+#c2ZMqFy`zEx{iA{c52u0xFQ<Y6Z>NF+@27$SAFF}_U#o%w"
        "pR0lb->ZTGKeK`Yyt9G=y|aP>zq5h@FSmjMAG?AAE%kx|A18wXUnheCpC^L?-"
        "zS3t9yfymA2)*n9kYW1+aZJkn=ym}mokI`k2Hh=*Fl5=mr;ZQ*JFeN_h*Cx-))2fpLK)+zjcHH|8;}{-hG4u-+hDv_h*IzpKXQ$-"
        "))8h@27?WpR0xf->ZfKzq5t{pC^X`-zSFx&j5%5#{!4~j}V9g%OQvY+arhq&nAchpE8I7LqUiF$3ch!&q0U+-"
        "$951|3QcX&qas=??s3L-${r9k5PyMpHYYczfp(+|51nnu2qNvuT_Ww?p25a?^TEbo>_<jpIL|k-dTtO-&u$P*<pwR&tr%J-"
        "(!dZ^J9nt|6_;(-)D#d|7VB--"
        ")o2h{%?o^|8Ix_pL2);zjKHJ|8s}}uXTt5?{$a*zITWMzjufN{&$E1|96N28+nKVTX~2ApLvJ^+j)or-+71v*LsKo-g}4w-"
        "+PDx4}6FMPke|1&wPji{(p!9|9^-A&Vz^o&x42pOQVPa&!dO}@1uwUud|2(@3V*k@8^gD-"
        "}{IH+arkr&nAfi&o+qy*F%W{&qav>&sB*6-)D&e|7VE;zjuiO-"
        "*<@u|96Q3&x45q&y$G)hXRTMk0y!&w?m2o_d|*Tk41_CuSJRi??s9NpGk@W-"
        "${xBzfp<;w^ND&uT_cypIM3mpJ$2!zh{a9|7VH<pKFQ&-"
        ")o8jzHf>Gzi)~H{%?u`|8I%{wQ`CAGjoapw{waDzjKNLzjulP{(p)B|9^@CkAsQ=ud|8*z4M9!FZYT9p96~m-"
        "vf&Ro)e1#pA(A$oid988#9XnpEHXB4>pSeol%Pd7gLJ@4^@i-"
        "{b!2;A8(5SUvG;7A9sraKX;1)e|L)lzjuoQ|96W5Uw?}N50i@mUHgjy^J9zx+j)!v*LsWs&wPvm%Ylpn$AXLk+oOyE`=g8kyR(b}"
        "`?HJ!ueOW=@3xErpSp|!-@1$f&&7-a@5PJ)uhonK@70U~pV^E8-`R`;-{*`1@8^sH|L2SX|L=?fzxRv+|M!dn-"
        "}{UL@BNGd{{M^u|No2v|L=_g|No5wyR(i0uhotMzweF$|L=|hzxR#;|No8xn-"
        "Px!j}(srpDvFA-!6{=pEi#Izc!Bo|2B^T-#(85zju!U|96i9pNo$I-;0j|pOcRQzmtyw|C5gb-<yvD-@A_j-"
        "Pw-<Pu-6KKmU&cU;mE+fB%mH|NoBy-)E2l-gl4!-*=D#--D0>o|BLQpOcUR-jk35-;<C6-=mNMpR<qx-?NYc-"
        "NBFoPsNY|&&7}eozaj2-O-Q&57m$YPt}kD&()9u-Q$n~Pv?*VU+0hlf9H?_-{+75|L2ebU+<6tANP;~KlhLVPxp`lU-"
        "ys#fA^3AzxR*=-}jIL|M!prUjL8+U;mH-pJ$Q+-)E8npM#PD--D6@pOcaTpR<wzozap457m+a{pXSbAMcU^U+<CvANP_1KlhRXfA"
        "^9CzxR>?|M!vtU;mN<UH6j$*LIWw*Ta+o&&8Ai&()Ly-{+J9|L2qfzxR{^-}jUP|M!#vzxS2`|M!*x@8_5T-}{&X-)ETu-*=e;-"
        "*=k=n<1bAkAa{9kE5UhpQE4xzoVc6|D&J+@28*wpR1q(->aYkzq6nM?d6~XXXl^-o+qIKpC_RL-Y1~~-zT90-"
        "J_ub52v95Pp6>*z9*srzbB#spR1w*pC_XNpKYcB^JAz2>!YXw=fkK1@8_rjzx${H|NE!{+asw0k0z-"
        "C&nBq?*F&iSk432h&qb*MpJ%B8zh|ie-"
        ")E@;|7WQJzjvtu|97bZkAtZK&x5G~yCbRsuO_MjpDL;XuSKc?pGm3$zh|lfpKGcDzHh1mzi+An{%@)R|8J@SuY;-"
        "rzjvzwzwfOA|L?5=|NpH5`>U=3udc2F@2;)_ug$Ik@6E0PzwfRB|L?8>|NpN7+oP}okHxS8&&99;pXaawzvr+5-{-"
        "Ib|L3p*zxS{L|M##0pC+;bpJ%cHpM$aj{pYd*AMdgPU+=O4Klic%zxT2NzxTER`)9fWpKiJW-)_1B@5j0VpUb)e-"
        "^;oJztg$`pGUg_-$%Owzt_J4|JT0)&mq79-yy&P{~^Ev&n3VD-"
        "zmTXk1@akpE1A!zcIi9|1rP<o;kn*pE<w+-Z{Vm-#Nen&n3YE&o#jUk0rtapDDru-zmZZzcIoBpE<$;oiW1#4>iLA*LlPO%OS`D$"
        "3e&fuXV@*?{&xmpLxgv-+9Oa&!fl!@1w{9ud~Pk@3Y7Pw{yw@ud~VmpEJt>@BPdI-"
        "@DHO+ab^bn=#M=+cD4rk2KH%&os~i*JIEE&vnoO&w<bakCD&<&ymmq&!f-+-=ok1|D(_X->c99pR>>czq8N+&$G}1-?PvH|Fh5n-"
        "n-BO-@DKP-zU)m-Z#+#-#5_$n=#S?kCD;>@2AoNpR3XW->cFBpR>{ezq8T;|FhBp-@DQRpC{7--zU=o-Z#?%-"
        "#60&Pq)(o^JCZo*Lv6j&wSVd@8{S8-}~4C&qdh+&sEt1-)GqZ|7Y0(zjxUJ-*?#p|99B}&x6?l&y(2#&sEz3zjxaL-"
        "*?*r|99I0&y(8%|L@%b|Nq?r|Nq|tk0s#(&n4jkpDE%3pR4i$->dQhzq9fJpC|JI-zW0|zjylr|9ATW|Ns92zaszxo+|(YpDO?Zw"
        "_^YUpCbVSyCDPvmnsAUk1PZOw?PC0mq`Qzw_^kYpKSyKzik8q|7`>VzI_A(zkLJ)_h$tIpQ{A}-"
        ">U@!zikEszb6L+zhejkpKAyMzxxaWk0uZUpFt1<k3|pzpJNaMpJxyQzh@8w|7Q>bzIPA<zjqJ=j)M>bkAn~c3!@MNkE0L+59bgA@"
        "8=K$pJx#R-"
        ")9j6zh@EyyLA);w{{c*pL`Sphk_IXyQ35X`=b;CyR#GnueKBepSlzSx5E?z_rnwekHr)Nx6>2@pV<@xpXU?<zvmPK|K}6~zwZ<S|"
        "L+t7zxNaa{{IvM|Nj&NpC%Op-zF6UpEeZ(pG6e|-$fMzpH&qDpJx>V-"
        ")9vAzwZ_U|L+z9he8+wyJHvw`(qdbyK@)=pL!SrkHZ)PpF<e~-$NM#pHmqF`)3^k-+mnfpUWKs-^(2X-"
        "`gDnzHcA{zi%J|KW8BWzh@x>A8#Q89qS<jw{9c@zwaaizeObjpG_qLzh@-"
        "_zk?+Mo{J>|pNk~}pQ|MU7t19B56vY5AMYgtKkp?2fA1v&zwadj|L-"
        "LOKmR2IpJy=xzwb5!kE2inpQ~j9pKECYpCNz)k0pQuw{?UAhe3z~w_}I{_hX0yw{wUCuXTt6pLvJ_kE4hKucL?q@1uwVud|2)@BN"
        "GepLLJ}pQDfi-=mNNpR<qy_ve%Y-~E&W@8_5U-}{&YpJ$l^-)ETv-"
        "*=e<pKYK6zoVc7pR1q)o+qILpC_RM7iXaZ52v96zx|{GmnNkHmqn!mkA<ZJpQoh*zo(@G|EHw`zqh3Wk0z-"
        "Dk432ipJ%B9zh|if|7WQKzjvtvkAtZLzHh1nzi+AozwfOB|L?5>|NpH6w{ETjzwfRCkHxS9pXaaxzvr+6|L3p+zxS{MAMdgQpUt)"
        "dk0s#)w{7MFpKbC3pR4i%pC|JJzjyls|Ns93z5@URzXJdSo(lj3p9=s4zaszyo+|(ZpDO?azd-"
        ";5w?hB~uSEa^pGg1&wPFASGh+Y*w_^YVzheLdzh?jhpKAaFzHa~ozi$8p{%-&T|8D>Uu7dysuY&*tucH72t-"
        "$~UC&K^)z2g7`FXsRR{p$b(FYf>ZZ|?vEKl=a#zxx0Lo&x~{p928|pCbVTok0Nv7efIA4@Ch4k3|6l4`%@cA7=psKW701e`f&%pJ"
        "xFCzh?mi{AU3K{bvCL|7QUNA8!E!UvB{fKX(BHzjpxy4}$>&kAndOZRY_59qR!EUF!h^K5qg9KW_pAzHb5qzi$ErJ?jDlFYf{bJ!"
        "b<1A8!K$zW@XTw*mwNuLJ}Hp9lm5mI?#}mkI;~jtm3@j|>C^yCDPwn<)eYmnsAVk1PZPGeHCdvq1y|w?PC1zd-"
        "~9w?hO3uSEm|zeNND6G;RFmq`Q!pGgD+2TTM6o=pS<pG^b=zD)!KzfA-"
        "L{!Ih~|4jr0zFh<azg+|bGh+k<w_^kZzheXhzh?vlpKAmJpKSyLzik8r|7`>W7j6UuH*N$3cWwj(w{8Rk_ih9PzHbBszi$Kt{%-"
        "^X|8E2YKYRoPzkCD)zI_A)zkLJ*Hhu&IH+}>Jr-"
        "B3ox5ESkuf+re_sawXugwGm@67}Rzu5!?zvl!5zwZPD|L+6@zxxCPmjVR@j|2q-k3|IppG5@(zeNQE|3w7^_D2N-_eTW;pG^e>-"
        "%SMszf}bU^=1VGb7utvpJxRGzh?ym_h$tJ|7QgRzjp-$kAnpSpMwPizk>w?|APet?uP{g?}r5ho{I$ppNj<q-irkU--"
        "`tVzmo+7@23R>pQ{A~->U@#^}_`O?ZpKIXU7Euoyi3R-"
        "N^+67s~|%SIY$i56uMxPt64c{pSS)AMXVOKko$uU+)D3fA0kZzwZSE|L+9^KmP>;fByvp|NjL9zD))MzfA@Ny=(>qzikEtH*N+5w"
        "{8XmzHbHuzi$QvzKaF~zl#P0zpDlWy~zdyH_HYDFU<x7ugwMoFYg8fKko(vzwZVFz6S>czXt~dzb6L-"
        "y+sEEH%A8qA58}YpG^k@A8!W)y@Lk?FNX&NABzVBpNj_sJ?{queeVYZKmP{=k17ZRuR#a|k4XpwuVV-VzhejlpKAyNziS8t|7!>Y"
        "zIzA+zk3J-?`H`FpKA#O-"
        ")jj3ziSEvyLk)*w|Wc&uY3#yueuBbuh|R)zxxaXzi$r&|8EZjk0uZVpFt1=k3|p!pJNaNpJxyRzh@8x|7Q>czIPA=zjqJ>j)M>ck"
        "An~d3!@MOkE0L-2g48qz2guB{o@b>59bgBFXs>hZ|4vM@8=K%z4H(RFZU1xANvplpJx#S-"
        ")9j7zh@EzyLA)<w{{c+pL`Sqhk_IYyQ35Y`=b;DyR#GoueKBfpSlzTx5E?!_rnwfkHr)Ouf-"
        "Gu@5K}Zx6>2^uhkR;pV<@ypXU?=zvmPL@8=W*|K}70zwZ<T|L+t8zxNab{{IvN|Nj&OpC%Oq-zF6VpEeZ)pG6e}-"
        "$fM!pH&qEpJx>W-)9vBzwZ_V|L+zAhe8+xyJHvx`(qdcyK@)>uXY#&pL!SskHZ)QufrGw@52}buhSR=pF<f0-"
        "$NM$pHmqG@BSPF`)3^l-+mng@5dbkpUWKt-^(2Y-"
        "`gDozHcA|zi%J}FYh1(KW8BXzh@x?A8#Q99qS<kw{9c^udXBnugxR`zwaajza}LFpDrZ?zeObkpG_qMzh@-"
        "`zk?+No{J>}pNk~~ovI}S8>=M*pQ|MVoyjEx7t19C56vY6AMYguKkp?3fA1v(zwadk|L-"
        "LPKmR2JuWl#=ugfR|ze6bmpGzqOooXor8*3>9pKB=u56dY8n@KGMmr5-JzkV$QkBTh>pUW)-"
        "zsoHI|H~}|zuPSYpKdS&zr!#DpUW@=o<}hRpGPqS8)q>DpJy=y563YCzy34?n<g~`mqs-NkA^h_pT{)>zsEHM|Hm~1zt=SczRxxU"
        "zt1)VJMT6Gzwb5#k48BJyKX)Nug*RMpH4pnuK_>=jtM{nj|o5oD<MDxt06!HuOUDLuOmPNzau~d3n@SZk10R|2P!}Wo-"
        "05EpDREFzAHckzbill{wqKP|0_TQzB@n!zdJw#r$Imjw_`vA_iI1|uWdjC?`=Q?zj;6eucJT&ud6@=@2fxrj{!jhk0U_@pCds8za"
        "v2e|06*J?k7P6?<YY7pDRHG-zz}`zcWDu^<zN<?PWm(XJ<hKooPV?-"
        "DyDt7i&QTS8G88?V~{i534~0Ppd%$zAHimzbirny=g)OH)}!!FKt2uuWdpEFRMZXud6}?y(2>eFDF9;A1gxypDRNIrvO9*hX_Ojt"
        "06=LyCFmbn<+#DyD3Bj`zb^OmnuXAw<<&g_bNmLk1Rw4uPj6a?<_<Fzc@q$x;aDyyE#MzwmL)vw>m@wt~^8puRKHqr$Iynw?RY%m"
        "q|nfw@E|<_en$qwpm03w^>94w_`*E_iIE1pKU}0uWdvGzimVW?`=c`|7}DBGkHV=w|PVazj;IiCwxQ%zI{XlzkNgm^CLwB>m@}5="
        "O#r2n<+&E+bKl^=S4*Xmq|qg*GWYL_h&@}zkNjn|9wRS=YvHAkBLPD&xu6@@25ospQ}X#zpF(A-"
        ">XFg|Eom=zq>^Q|GPy5yD3Hlw<<;iuPjCcw@F3>uWd#IzimbYuZczkud7A`zpF+Bw*yB6uLVa0p9x0<zb8iopDRZMzAr}vzb{7w{"
        "x3%a|1U=b{cT4CH*ZG-cW*}o{i{a=FRw=gZ?8uLKf6Z+zq>~SuR%xzk4Z=buSrM*?@34mu31O~uUSY0uVY9Azhg)QpKC}2uWLvIz"
        "iUVY?`uc||7%DDt$0WTuX#uWCwfQ(zI#Xnzk5go=R-*Zk4Z@c&q+xH?`KH_pKD13ziUYZ-)l((|7%GEzk5jp|9eRUuSrS-uWL#Kz"
        "iUbauLDa2{cB4EFK<f(Z*NNkKYL3Azk5prr&vq`w|YzjuY61duh~olzxzxC_e)O%uT4(`?@dnxzgbTNzi&?j|8GwOzk5#vuZvFv?"
        "~6|ahe1#Tw_{KQ_hV25w{uVguXRuapLtLOkE2ioucJ@|@1sxzud`4DpCeHO-y=~3pEFSe@BLH+_h(fE-+fgC@B3H;?`K&ApKDnJ-"
        ")mU}-+NgEuWeuiud84LzawD;pDSSmooQhN7i(bz536AWn<-"
        "@kmq}#=zkOu{kBMajpQ~jAzpG^g|EpyLzq@4wk4b3+pKECZziVj(|7&Rkzk6u}zx!|mk0x;hk413=pJ#Cdzh`j-"
        "|7URozjtv2kArapzHf2_zi)B`FYj^$zwdPf|L=7K|NnIaw{CU>uda3kug!J@zwdSgpDuR<pG|iJuWot-ugiJ_pG$iLzuSKVp8<db"
        "js<`Oj|G4P8zF!Mn<0P%pCNz*pCf<-"
        "3nhRAk0pQv2PS|7o+p3=pC^C>z9)bLzbAkM{wIJ0|0jS1zBhmbzc+vcpKX8ykAZ*$kE4JDpQC^TzoUQz|D%8e@27wSpR0fb-"
        ">ZNGzq5b@?d5<3XXk(fo+p6>pC^F?7iWP452t|yz9)hNzbAqOy=8&~H)nzbA8mpJpKXE!y`zEzFQ<Y8AFF}{pR0ldA18wZpC^L^n"
        "<0b*yCsAKw<d%HpDcs~mqCOCw?%{m_h*CzpKXK$-))2hzjcHJzx{*+mnMY-mqmpHkA;N<pQnWczo&%+|EGlnzqf@1pKXQ&pR0xhz"
        "ORM^zpsV_H}8f7pC^X|AFqc5j{t}ShXRNMyCaAM`y+@1k0yu&uO^5D?<R-@pDKt1-zta%zcPpfx-"
        "*CbyEBLct~Q7SuQrGTo;rvGpE`&H13`!che3!0k3on8pFxNOzd?uu|3QcZw?l{ok41<CuSJLi??s3NpGk-Wzfp(;wo`}%w^N7&u2"
        "qNxuT_Wyo>_<lpIL|mxnYO|`C*6zwPJ__Gh>JZk7I}gpJRvww_}I|zhj65^J9nv|6_;*pJ#{!zh{U9?`Mbv|7VB<pKFK&-"
        ")o2jzHf*Gzi)^H{%?o`|8Ix{wQ`6AGjoUpw{wUDzjKHLt#pV4D|LtjuXTt7Cw7PgzITWOzjufP8+nKXpLvJ`4}6FO{(p!B|9^-"
        "Cj)RB<kAsK=u7ijKuY-sL?t_Q~?}La0u9Juauak%b3!{hxE2D@6Yomw+kE4hLucL?r>!XMS@1uwWE3=3Mud|2*54wm1=fj8u@8^g"
        "Fzx#*;|NDpp+arktk0yx(&nAfk*F%W}k41?D&qav@pJ#~#zh{XA-"
        ")D&g|7VE=zjuiQ|96Q5kAsN>&x45syCaGOuO^BFpDKz3w?m2quSJRkpGk@Yzh{aBpKFQ)zHf>Izi)~J{%?u||8I%}uY-yN{p*SZF"
        "Yk&3Z|{l(p96~o{b!2=A8(5UUvG;9KX;1+zjuoSvoeeXt2B%Rn>dUFvq6jm^J9zz`)!N_w{DCC_il^?zkG}YtAUIJ>w$~}hk}d*r"
        "-F<G=Yos`tC5TZr;>~WkC==EyQ7Q*>!XYW`=g8m`>Tuuuda*)@2-"
        "plyR(c0ueOW?pSp|$zq*VB|GJC>?!Jr!@4k!#x5JDC=fjKykHw4xuf>c6@5PJ+_sfg~ug#1E@6C(^x6_OSuhonMpV^EAzuAlg|Jj"
        "TL?%j+8@7;_9pXZDOzvqku@8^sJ|L2SZzwe9$|L=?hzxRv;zx#{?|ND#tYyFG_@BNGfXa0-"
        "?{{M^w|No2xzweC%|L=_i|No5y`)!T{w{DIE`>T!wuda>+_sfn1ug#7G@6C<`zweF&|L=|j`zMbCpDvFCzc!BqpG}Vhzju!W?}v{"
        "BpNo$K-;0j~zmtyyKmU&efB%mJ|NoB!pGA-apJ$K+-)E2no`aACpM#JDpQDfjoxzX<7sHSQ55<rKkHwG#-"
        "Q$o159g2sALoz+Kj)AHPv?*Xf9H?{pXZPSzvqwy{O6Da{pXMb|L2edAMcO^U+<6vKlhLXzxR*?pJ$Q;AMcU`mx7c8kA##2*Ta+qk"
        "HwS(pT(2}zr~aU&&8Ak|HYI9_s5h3pUsp6-_4W+ztxlk_2!fWbLW%<pXZbWzvq+$-"
        "{+JB_ve%Z|L2qhzxR{`|M!#xpUsv8zxS2|pNE$O@8_5VpJ$l_-"
        ")ETwpKYK7zoVc8pR1q*o+qIMpC_RNzx|{HmnNkIkA<ZKpQoh+zo(@H|EHw{zqh3Xzx${Jk0z-"
        "Ek432jpJ%BAzh|ig|7WQLzjvtwkAtZMzi+ApzwfOC|L?5?|NpH7w{ETkudc2Hug$ImzwfRDkHxSApXaayzvr+7|L3p-"
        "zxS{NAMdgRpKiJYpUb)gpGUg{zt_J6k0HPWpCP~mzahW`{~^Exw<Ev=k0rnauO+|)?<K$lpDDluzcIiBwlly4w==*5t~I~}uQk8~"
        "o;kn-pE<w;=cB*`k0rqbw<E#?uO-3+pDDrwvmwL;w{64(_ie-"
        "kw{6A*udT)epDo7(t0Bk)>mkSlt1-v~r!vR{k2uH#he5~$r$NXB=RwE>r%}iRw`0fz=VQnO_iM-muWiT#?`_Bgw{yq@uXV@-"
        "pLxgxzj??6|9Qv+?tRDv?|sMwkE6&0ucOEW@1w{BudB!e@2kiJud~Pm?z_kY@4LtZ_iM@ouWiZ%?`_HiudB)g@2koL?<dOypDW7*"
        "-z&=mzcb4O=eo=U=h@5z@BPdKzq`)_|GUown<3BymqE}3*JIEG_h--"
        "qpKZ_t-)+zYzje?AkActxkE758pQF$OzoXCu&!f-;|D(_Z@2AiNpR3RW->c9Bzq8N;_2bY4?d8w}XXnrao+r@+pC{1--Y3xn-zU)"
        "opKa0vpR3XYpC{7<^P|)R>!s8L=f%_n_vh3Ezx~t%|NYbi+a=WmmnPK&*Cy2jmqpbC*G1I?zqi)}^JCZq=fl_p@8{SAzx&t(|NGb"
        "k*F)I^k44!8&qdh;pJ&+wzh~J5-"
        ")Gqb|7Y0*zjxUL|99C0kAv9+&x6?nzjxaNzwg}y|L@%d|Nq?t|Nq|vk0s#*w{7MGuWjlCudC_=pKbC4pR4i&pC|JKzjylt|Ns94z"
        "Apd;zb^m<zpDTRz9#_%zb63&y`upIFQ)+oAFBZcpQ`}{zik8spQ{B0zbXg?t}X}#uPz7$zexxMu1yF9uT2OAziS8ut!xMdD{Tk`u"
        "WbkgCvFG@zHbNxzi$Wyu8Rl-uZsu;E2{_vud4_JyCVq&uO<lvw?hd9uSE$3pGgS?zh?;rpKA#Pzi$Zz|8EHeuY(B%{p$$@FYgHjZ"
        "|?~OKW_^Kzi$f#t1Ju!r-}>(udWOQugwevzwZnM`>PEFugwhw@68PbzwZqN|L+Y2zb+32zi$r(zl#qAza|g`o-"
        "PmtpDqvuzh@8yzk?73o{JC#pNkL$y`m5WJEIT<yQ2^VzoQTZovIK88><inpQ{iB53Udey}=L#FU1fAuf-4royiad56ut-"
        "z2guCFXs>iKj#nyzvmDIAMX$aKkpC)fA0_lzwZzQ|L+h5KK~E}KmQN~o(B;Hp9c{IpC%Cno+l9npC=IopJx#TpMwzv{pS${AMX(b"
        "U+)nGKkpI+zwZ(SyQ35Zx5E?#uf-GvzvmPMzwZ<U|L+t9pC%OrpG6e~pJx>XzwZ_Wn<^LuyFnNQw?Y^Nn@Jc2mr57~k4zW^yJHvy"
        "pKcfhzit=>|85uszJ3@5zkV16uYwo_kBS%tufrGxzrz>>pUW5pzsnc}|H~K!zS|fDzuOoEz4{mhJNp;~zxx;kFa8(>p8^>Ljs_V8"
        "j|Le9k0u!fpF<f1jYJs*3q=_Pk3|^;2SynMo<|u4pGO%5zDF4azegDb{zn-"
        "F|3?`GzE>FqzgHOrJ7*aMpJy2bzh@Z*`)3&i|7RHmzjql0kAoQn@5dPhpUW8q-"
        "^&>Vzit`@zsnj0zegJdySf|&yV)ECuiP93zy2Hriv%47yCxk4`)3^myMrACkA@uuuZA53?}i-"
        "(pNbs?yOSLSua+GJpPC&7pT`{qzsDT~@5dbl|HmB#pUWKu-^(2Zzt0^7|IZx-zt<fF{@)!1|KA-"
        "2JMSF@d+!|uzwaFd|L+|I|Nk8Yzt0~9|IZ%<Jnta|J?|j}Kkp$0zwaRhKkp?4zwadlzi%l8FYhS@ugxt5zwa#tzwa;wAMY^*pUXJ"
        "~zt2AfzbQZkt}Q?XuPs0YuO&eRpD95Frz%JVr%6Z!uWd*Lud7G}_iIT7ud7J~@2g1#zbi`xyCF~on<-"
        "EQk1S9Hw_{KRuYphnkBLwPucJ@}zoSqEpQ}&>zpGFM|Eo|1zPnHbzq?Qcz4=fDFa1yjp8-"
        "(?js;N#j|EW$pCeHP3nftnk0ntB2PRPko+nWSpC?fTz9&%yzb8=z{wGld|0huezBf??zc*0@@261(pQ}*?-"
        ">XptzpGLOzb8`#_h(fFyLngzw|ZCwuY6bquew+Tui01yzx!APhXPpzyCYczk0x0KuO?Xq?<QFVyE9n@uQpi)pE_9uk40GpuSHn}?"
        "?qV!pGjE-uT@zEpIKQ2pJ!PGzh_wm?`K&B|7TeRpKDnK-"
        ")mU~zi(Lu|8H3Zzjs*${(o5o|9@EpkAqnSuY*|y?}J$duaj8?zi(Rw|8H9b`>S0A@4j6HugzTr@6BBW@7-"
        "MmzwccI|L<J||NmVDzAs?~zb|10KdWH{zpG&dFRx(*E$v|izpG^hze#BYuT5zMziVj)zi(*;u8U~}uZw8~ud8VVC(CICFYjpur;2"
        "R_ugz@*zwd1YpQ~{Nzi)d5w_}I}ucL?spQDfk_ve%a@8_5WpJ$l`-"
        ")ETxzo(@Izh|ihzwfOD|L?5@zvr+8pJM<9zheLf|6>3K?`Hr8pKAaHzjFWv?c)Fj4`%@ey<-9fFJ}S<A8P^zpKAgJpFso$zd-"
        "~B|3L%>w?hO5_d^5*k3|FquSEm~??nU#pGgD;zflARu2lpEuT=yFo>>G2pIHP3Gh+k>b7KSspJN0Dw_^kbzheXj^J4@C_hSSG|6>"
        "FOpJxOHzh?vn?`H%C|7QdSpKAmLzHbBuzi$Kv{%-"
        "^Z|8E2azjFizuXO|lCw2q|zIOx$zjp)%pLqlZ7kUH+4}1g${(l4p|9=Dq=feaB@8<*tzxxCR|N8_6k3|IrpJxRIzh?yo|7QgTzjp"
        "-&kAnpUw?hU7uSEt1pGgJ=zh?#ppKAsNzHbHwzi$Qx|8E8cuY(2#{p$t>FYg8hZ|?>Mp92R5{bvUTA8!W+KX(TPzjp@)k7Ec1uVV"
        "-X?_&rCuX6|n@B0h}pJNaP@8=W-pJx>Y-)9vDzhfW<pKBlnzxyNxk0vDsk3}U0pJycozh@-"
        "||7Rrzzjq}Dzi%c6k3%U2uWl{|ugfk5kHatqpUXA|pGP+ak0U?^uOmPP?;}74t}{ReuQNaf=VL$yk0U__uOmVRt06=N>mfu2r!qt"
        "ak2pjIhe1RJr$Iyp=RrgUr%^-"
        "(w_`*G=VL?$_hUo`_iIE3uWdvI?`=c|uXRKQpLs+Ezj;Ik|9M0P?tMfC?|noD_iIK5uWd#Kud7A|@2f@z?<YqFpDRZOzcWV$k7Gy"
        "%uVY9C?_)>?uWLvK?`uc~uX9KS?t4fE?|VoFuWL#M?`uj1=Xy*A@B2&!zk5#x|9ejck0W6QuWM=spKEdkzjt>ApCf<<kE4JFn<0b"
        "-mqCOE_h*C#pKXK&-))2jzjcHLpKXQ)pR0xjpC^X~k3onAk7I}ipJRvyzhj67|6_;-?`MbxpKFK)-"
        ")o2lzjKHNpKFQ+^J9z#>!XYY=fjK!@8^sLzx#{^|ND#vzju!YpJ$K;-)E2p-"
        "Q$o359g2uPv?*ZpJ$Q=*Ta+skHwS*&&8AmpXZbYzvq+&-{+JD|L2qjzxR{||M!#zzxS2~k0HPY=VQnQ*JIEIkE75A&!f-"
        "=zasz#o+|(cpDO?dw_^YYucH75pCbVWyCDPzn<)ebmnsAYk1PZSw?PC4mq`Q%w_^kcpKSyOzik8u|7`>ZzI_A-"
        "zkLJ;_h$tM@23R^pQ{B2->U@&zikEwzpDlZzb6L=k17ZUuR#b0k4XpzuVV-YzhejopKAyQziS8w|7!>bzIzA<zk3J=?`H`IpKA#R"
        "-)jj6ziSEyyLk);w|Wc*uY3##ueuBeuh|R-"
        "zxxaazi$r*|8EZmpFt1@k3|p%pJNaQpJxyUzh@8!|7Q>fzIPA@zjqJ^j)M>fkAn~gkE0L=2g48tz2guE{o@b^59bgEFXs>kZ|4vP"
        "@8=K)FZU1!ANvpopJx#Vzh@E$yLA)?w{{c<pL`Sthk_IbyQ35bx5E?%_rnwikHr)Ruf-Gx@5K}cx6>2{uhkR>pV<@#pXU?@zvmPO"
        "@8=W;|K}73zwZ<W|L+tBzxNae{{IvQ|Nj&RpC%OtpG6f1pJx>ZzwZ_Y|L+zDyJHv!ufrGzpF<f3`)3^o@5dbnpUWKw-"
        "^(2bzHcB0zi%K1FYh1+KW8Bazh@x_A8#QCw{9c{ugxR}zwaamzeObnpG_qPzh@-}pQ|MYKkp?6zwadn|L-"
        "LSpKB=xpJy=#zwb5&uOUDOk10S0w|PVduX#uZhe1#Ww_{KT_hV28w{uVjuXRudpLtLRkE2irucJ^0@1sx$ud`4GpCeHR-"
        "y=~6pEFSh@BLH<_h(fH-+fgF@B3H>?`K&DpKDnM-)mV1uWeulud84OzawD>pDSSpooQhQ7i(b$536AZn<-"
        "@nmq}#@zkOu~kBMampQ~jDzpG^j|EpyOzq@4zk4b3<pKECcziVj+|7&Rnzk6v1pCNz;k0pQyhe3!3uXTtApLvJ}kE4hOucL?u@1u"
        "wZud|2;@BNGipQDfm@8_5YpJ$l|-)ETzzoVcBpR1q;o+qIPpC_RQzx${Mk0z-"
        "Hk432mpJ%BDzh|ij|7WQOzjvtzkAtZPzi+AszwfOF|L?5_|NpHAudc2Kug$IpzwfRGkHxSDpXaa#zvr+A|L3p=zxS{QAMdgUk0s#"
        ";uWjlFudC_@pR4i*pC|JNzjylw|Ns97z6SsZzXt#a{s#aE{|5jFz83%pzZU=qz9#?(zb60){wDwk|0e(lzBd2}zc&B~zh?jl|7QR"
        "QzIOl!zjpu#zk>h>|APPs?uP&f?}q>go{InopNjwpzLNk5zmot6zoP&M|Dym1@23C=pQ``}zq0@cy}<wo{lNeTFU0@|Z^Zxzuf+f"
        "e?8N{G?Zp5H@5KNJXU6~toyh<Q56u7wz0m*&FVz4DuhjquAK3s1pV<Hiz2g7~{o?=#?d1RnW##|~FXsRVKj#1lXXgM2Z|49Af9C)"
        "Qzvlo5@8<vr{O14&{pSD(|K|V*AMXGNKkontfA0VYzwZDD|L*_@FZTclKlcC#zxMzLANv3ZKK}p+KmPy-"
        "e*XXnfBygo{{H|7|Nj68o(BO4p9cX5o+kkapC<tbA7=pwpJxFGAA<o1pMwDi4u=5<4~GE=52pbL4aETn9p?cEJ?8-"
        "kedhrP{pSG)AMXJOU+)13J@)|!z6SybzXt*cz9#|*zb66+KW736zh?pnA8!H(KZ61Yyn_M=y@LV>zk>n@E{6gLFNXpMABzGApNj$"
        "ry`usMFQ)<sAFBcgpQ{20EyV%|9mxU+oyh_S56uDyJ?8=l9qR%JAMXMPJnsSsJ?{btKkotveD4AXeeVJYfA0bazwZJF|L+0_KmP&"
        "<9tQ&m9|r>no(BU6p9cd7A14C{pC<zd9cKdw9fJc14~GK?J@*3$zeNNH|3w4{_D2K=_eTT>o=pS@pG^b^zEuPWzf}YXb7uqyzh?v"
        "p_h$qM|7QdUpKSyP7j6UyzjXu%H+BRFw{`>wzIOx&zjp)(AAAG|pL_%ex5ESo_rnATuf+ri@5KZNuhj$ypV<Tmzvl!9@8<*v|K|h"
        "<zwZPH|L+6{zxM<P{{I9B|NjICpG5@-"
        "pJxRKpMwPm{pSS;AMXVSU+)D7zeNTJpG^h`zh?#rzk>z{o{I(upNj?vpQ{E4oyi6W7t00+56uP$AMXYTKko(zfA0nezwZVJ|L+C}"
        "KmP^@o(BgAp9cpBpC<<h7e@yO4~GW`J@*F)yCVn)`y&VluO<ix?<NQcpDG9lzcL62t~Lk=uQmt>o;nB!pE?K#zd;BH|3L@{uSEz5"
        "??ng*pGgP^zflMXu2l#KuT=;Lo>>S8pIHb9xnT$h`C$kMzhejp^J54I|6>RUzh?*t?`H@I|7QpYpKAyRzHbN!zi$W#{%;5f|8EEg"
        "zjFu(t#k+oD|HA6uXP9rCw2%3zIO-+zjp`-"
        "8+ix_pLqxf4}1s+{(lGv|9=Pwu7d~&uY(8(?t=&j?}G>ku9FA|uagJ}E29VqYoiDVucHVE>!Sz=@1qC^E3*g)ud@gU54s2l=femH"
        "@8<{zzxxOX|N96Ck0uESk3|UxpJxdOzh?;u|7QsZzjp};kAn#ayCVt+uO<ozw?hgDuSE(7pGgV`zh?>vpKA&TzHbT$zi$c%|8EKi"
        "uY(E*{p$({FYgKnZ|@2Sp92dB{bvgZA8!i?KX(fVzjq4=t27J<n>Y*z^J5GMtAPv%>wydir-BR!=Yk9fr;-"
        "c^kC+SyyQ2&U>!S<^`=bm9`>PBHudWOT@2(68ueJ;bpSlbPzq$+v|GEqa?!F8N@4gHO=feyLuf+@q@5KxVugwey@68Mduhk3)pV<"
        "ruzu623|Je)(?%fOs@7)Xtzvm1H@8=8%|K|({zwZnP|L+V4zxNCXzxxab|N9IGYyAue@BIu2XZ{Qb{{IXJ|NjgKzwZqQ|L+Y5|Nj"
        "jL`>PHJudWUVugwk!@68SfzwZtR|L+b6`zH?wpDqswzcvpDzjqG^?}rZvpNkI&zmpFLKmQL1fBz2%|NjpNpC%9ppJxyVpMwwxouU"
        "v38>0{ipQ8{6oxu<Y55*7&kHruO59bgFALkGVKj#n#f9DVgpXU$=zvmDL{O1q|{pSz}|K|`0AMX$dU+)kIKlcy_zxNObAMX+fkHr"
        ")SpXU?^zvmPP|K}74zxNafn?V=|mqHi_`)3#kpKcfk-)<NPzjhc1kAfHokHZ)UpTigkzrz>^|HBvv@5dMjpUW5s-"
        "^&;Xztb29`QsP}?dBK=Yv&jU@8=i@o<|u7pGO%8-bWb--$xk;8)q2^TW1*vpJy2e-)9*JpKclmpUWBupGO-A>%|-"
        "h=f)fe`{x`8zy2Hu|Na~Zn<gCy+a?_d+k+hlkA@ux&xRccpT`{tzsDU2-^U#Y|HmB&zt<fI|JNM|zt<lKza}6Eo-QB=pDrK>zh@u"
        "_zk?tMo{Jy|pNk*}y`mrpJEI^7yQ3fozoQ@sovI)R8>=7)pQ|7U53V2xy}=*|FU24Tuf-"
        "q;oyi~w56vJ5z2hJVFXtc#Kj$C_zvmzbAMYRtKkpz2fA1g&zwaOj|L-"
        "6OKK~#HKmQ;Io(CZap9dibA0{CPpC%y)8YdwL8z&(Mo+lv)pC=&*pJyQmpMxO?J?9|^{pTSFAMYUuU+*CZKkp(4zwaUlyQ3rsx5F"
        "d|uf-$?zvm<fzwaan|L-ISpC%;;pG74IpJycqAMYgyzwagpn<^*>yFn-jw?Zfgn@K1Lmr5uIk4z{CyJIK_pKd4!ziuc9|86J<zJ4"
        "eOzkVnPuYxEDkBTS=ufr$^zr!d9pUWr+zso2H|H~){zS}4WzuPDXz4|B!JNqaIzxyZ%Fa9V9p8_cejs__Rj|M3S3nnQDk0vPypF="
        "4KjYKI33q>gik3}g62SzCfo<}JNpGPSOzDFqtzegzu{zoYY|3@hZzE>#-"
        "zgH;;y=Ey08)qp9J7*~fduJ&KpJyouzh@~3`)4T#|7R%(y>=-GJ9jAvzjrAJAATta3xg>LkAo=)y~8O8FUKhe@5d<!AIm8SpUWu-"
        "-^(cozE3I$zfUR%ziuiBJ8voozi%oCzso8Jzeg(wySgk0yV)!VuiPvMzy2%;iv%qQn<gy?yCy9N`z9?2yEZKd`)4f(yMrwV`-"
        "3eAkA^J>uZArM?}jZ1pNcIA--;~=yOS*lua+$cpPDTQpT{i-"
        "zsD^I@5e0&|Hmx|pUW)>zt1fQ|IaN5zt=4Y{@*PK|KBYL{q8LYJMS$Bd+#j>zwa#w|L-"
        "jbd;cv6|NkuryDlyWziuuFzltshu8uAUuZ}JVE3PgGudXf#zsoKNE6pwlugxw9C(bSizRxZQzt1iRJMS(Czwa&xzt1lS|IaT7n<g"
        "*_pMo$5kA^S^pTjT+3&k)9kHs(u2gWc6pT{r=zsE2L|Hm*0zSl4azt=Dbz2-"
        "0o{pK(T8|N?xJLfP6d*?6+pXV?LzvnOr`{ytS|K~6WJNGaMzxOZ*AO0{1AIC8WpT{u>KgTi%zsE8NAI~xf9quv+AMY{<`{y(WpT{"
        ")_zsEKRyLLDTi-"
        "I@^yTdpL`@=X0kH$C%uf{kC@5VR?uhuvSpV~MGpGG+dzeYL;pH4amoys~08_PNfpUXN356(IW8%H|`pGP|g`~Ex#`^P;9pUyo9-"
        "_AV<n~FXNpUyrAzs^1g|IR)LzurCwn+87!JJ&x5zt=wqAKpI*zX3o9{{cV<t_45{uLVE|o(Vt*p9w$+z7aqOzY#zPt`$HCuN6QDo"
        "*6(0pBX?1yCFabzac;f`yoIG{~<sKzau~h|06&MD<wb(uO&bTCni7$z9&Ekzb8Nl?k7M9?<YVA{wF{P|0h5Qn<+pDpD92Ho-"
        "05IpDREJ4=g|kk1Rk4zAr!szb`-"
        "t{x3iX|1UrYyD>lrzcD}vzB51wzcWAxFEl_1uQWgiDm6d|D>Xm}t~EdiuQfmjzBfP!zc)Y#A2>h=pEy7Wo;g4WpE*DX4m>~z4?I8"
        "!{y#tn|35$ow_`vE_hUc^uXR8OpLswCuYo`akBLACucJT+zoS41@1sBn|D!+%@25ZrpQ}I!zpFq9|EoX<ud_f1zq3FHzPmsOzq>#"
        "P?d3oSXXii&z4<^0Fa1CWp8-J#js-yoj|D*ppCdsC3nf7ak0n6}2PQ!Xo+m*FpC>^Gz9&Hlzb8Qm{wF~Q|0h8RzBfS#zc)b$2ZKQ"
        "fy`w=0{i8t$52ry0FQ-8WZ>K>B@25csAFDwKU#md~pQ}L#-"
        ">X3gy|Y0GFSkJmAG<*azX3uBuLVK~p9w+;xgkObzav5jtt3JSD<wh*uO&hVz9&Kmzb8TnohU*G8!18vpD98JpDRKLzAr)uzb`@v{"
        "x3oZ|1UxaooPY{7i&TYt${)a4~aqukBLGEy`w@1FQ-BX53525AFDzLKdV9rf2%?WpQ}O$zpFwB{HsC;{i{L<|Eod>F0VoeFRwxfK"
        "f6K*zq>*RE$u=GodH7#4+TRAj|D>r4<|ziA16ZyKPN*7e<wo-pC>~Izb8Wo{3k;Q{U<{R|0hET9xp=(A1^})KQ}`Nzc)h&ZKp#B9"
        "jikKJ+ngyFSkPoAG<>cyCFmf`yoUK^CLtE>m@`8=O#o5n<+#HmnuXEk1Rw8yD>xvw=zTsuQWsmpEyJaw?RY*_d!Gm=S4&amq|njw"
        "^2k0@nJ*=w_`*I_hUo|_h&>1pKU}4zimVa|7}DFuXRKSzjZ_ipLs+GzI{XpzkNgq{(VFU|9wOV@BKsw_h&^2@25owpQ}X(-"
        ">XFkn<+*Jmq|tlzimbczkNmskBLSIpQ}a)zpF+F|Eop_zq>{Vj|E2vpC?BMzb8is|0hQXzBfk*zc)t+H+M$}FSkbsAG=2guK-"
        "90rvgX_j|fNzt071TBSA<Ar$I;vuR%x%zd=X{??Ffi|3OFy=R-"
        "&cuSG}*??p%mk4Z=fpGimvzez|4|4B#)u1!b?uT4k@?oCJt?@dSuuTe+{zfnjCu2o0~uT@A0o>@o;pIJx<zF9~Jzgb8K<zh$(V`E"
        "4NuVY9Ezhg)U=VM3+?_)>^^J7Q||6@o9zh_7Y?`KE||7S=DpKC}6ziUVc|7%DHt!zjL?QBR0uWd*O?`=p3CvHdxXKqLczHdkfzi&"
        "tg{%=SK|8GbLuX9KUzjH_kt#n8TuXRWWCw52(zIR9nzjsIopLs|Kzj;Uqw|YnjzI#Xrzk5gs{(DFW|9eOX4}3@nFMLP{uY5=d{(n"
        "da|9?mbu7gMjuY*Vk?t@4O?}JDPu8T+ruZu_s?u$qW?~6zXu9HXzuaig!ucJr^@1sZvud7H1@2f}%ud_%9=fg+{uh~cl@8?Jezxz"
        "lC@B2sy|NBS?hXP3mw?jz?_d`htk3~rcuSH1+??p)npGipw-$_Xbw^K<7uT@D1pIJ!=pJz!3zh_AZ?`KH}|7S@EpKD17-)l(-"
        "zi&wh|8GeMzjsLp{(ngb|9?pckAq1FuY*Yl?}JGQuaij#{p(2xFYieRZ|_M6Z~sXMw?j$@uSH4-"
        "k4Z`hpGisxze!36u1!h^uT4q_zh_DapKD48ziUbe|7%JJt!zpNuWd>QCvHjzzHdqhzi&zi|8GhNzk5muuY*bmu8T?tuZv0uud7N3"
        "C(B9*{p(5yFYihSZ|_P7j{{2xp94z>zXMAMo(oF|p9@O}pDRlUok>dw7fVYB4^2x5{bx%EA8$(tKW|G2e{V|&zi&$j|8GkOFLz4_"
        "KX*$AzjsRrAA3s(KYvRI4~t6(J^M=t<3UUa^J7d1w|Yzn_j*hSuY61h?|e)Mr-Dof=YmWKr;1Dn=ZZ`Sr;<zvkC;pdub4~-"
        "=fg}0uf<FV@5M|Augy#d@6AjIuhmQlpV>?Zuh~opzu8O(@7YWU|Jh6k?%hlX@7+uYzvoN{@8?Vi|L05yzwb;4|L;r)zxPZCzxzxG"
        "@B2&$|NBe`@BK^&XZ}nG{{Kt}|Nl$~ugy&e@6AmJ@7+xZzwb>5|L;u*|Nl)0r;1Jpugy*f@6ApKzwb^6|L;x+j|@);uT@V7pIJ``"
        "zi&?n|8GwSzjsdv|9?*i?}twapNmfjzl%=@|BFuuuai#*zmrc0znf18zq?Nez1dF)FWpZFKmSh%Z~spSfB#Pi|Nl=2n;}pLkAYAK"
        "kE2ispQBI+zoSqH|D#X{@25}*pQ}&^->Xmvzq3#X?d4DiXXj7|o+nWVpC?fW-X~EA-zQNBpQ};`pC?lY^J7>D>!Vl*=fhYC@8?(u"
        "zx!AS|NB@7+ap;Bk0x0N&n8(2k40Gs&qY}XpJ!PJzh_wp-"
        ")C6}|7TeUzjs*(|94pkkAqnV&x2VAzjs>*zwccL|L<K0|NmVG|NmbIyCGl*n<-"
        "!jk1Svaw_{)kuYq6)kBMLiucKfHzoTFXpQ~U9zpG#f|EpjKzPn%uzq?=vp8;VAjs;-"
        "|j|E`}pCe%i3ngI)k0oIUo+n`lpC@4mz9(S_zb9b`|0iJxzBgeAzc*nBy`y0WFQ;J$@26o1AFE*qpQ~XA-"
        ">YE=zAs`3zb|44zpG*hzb9h|_h)4YpQ~jEzx!wihXQE`yCZ1``y*)xk0xmduO?{-"
        "yEADBuQq82pE_v>w?k<Nk40$+uSIDHpGj#5w^L~duT^OXpIK=LpJ!<Zzh`L(?`LTU|7U3kpKECd-"
        ")m_Izi(*>|8HpszjtW}{(or*|9@!+kArCluY+j_{p)E6FYjpxZ|`Xczba}7uP$l`ze#EcuT5$QziVm;t!!!tD{X2BuWf1wzi(;?u"
        "8V32uZwC3E30Y<ud8YZzi(>@|8Hvu`>SmTugz@;@6Bxpzwd1b|L<)G|Nm_WudZ$gugz`<zwd4chk|ejyQ6Rj`=f9OueNXqpSo}ek"
        "Hv5Zuf=c(uhnn}pV@E-pXYE0zvplW@8@s`|L1TBzwdAe|L<@JzxQwm{{L_Y|Nn3ZpC)k#pJ#ChpM!A-{pWEAAMbGpU+-"
        "}Uzb0}BpDuC;zh`m?zk_lJpNnz`ovLyO8>?~%pQ~~RAMbJqKksq~zwdGg|L<}Lo(FRXp9gaY8z*xJpC@w&zwdSk|L=AP@BVlQ`)7"
        "Fw@5gxvpUZg&-^+Ojn@M^Imr8mFzixU6zkYfMkBWK-pUZj(zsq_E|I2y^zuS5Uj|O`PpGSKLzejrr|3`ZWzE^t)zgK$*J9m2szju"
        "2Gua<uZpPGLNzt4XN|IdF2zt?{V|KEQId;fn3|Nnmoo+p3^pC^C_pQC^XmnMV=mqmmK_veHNpQnWg-"
        "=~ELzo&)>k0yu+pFxNSk41<GpJRv!pJ#{&zh{UD|7VB@zITWSzjufTj)RB@kAsK^3!{h#kE4hP@8^gJpJ#~(-"
        ")D&kzh{aFyLF5Rw|0yOpL~o6hk}d<yQ7Q<`=g8qyR(c4ueOW`pSp|)x5JDG_rr_`kHw4#uf>cA@5PJ=x6_OWuhonQpV^EEpXZDSz"
        "vqky@8^sN|L2Sdzwe9)|L=?lzxRv?{{M^!|No2#zweF+|L=|nALoz=U+0hrpXZPW-{+7BANP<5pT(32-^G*&pVgEIpXZba-"
        "{+JFpQoh=pJ%BEzwfRHpXaa$pCP~qk0rnew{^q_he5~)w`0f%_hZNiw{yq{uXV@>pLxg#kE6&4ucOEa@1w{Fud~Pq@BPdOpLNg(p"
        "QF$S-=ok7pR>>i_vh3I-~H4G@8{SE-}~4IpJ&+!-)Gqf-"
        "*?#vz9#?)zb60*pKSmMzoP&NpQ``~o+kkbpC<tc7iR$p52pbMyCnn(w<ZJ$pDY9kw?zaApKSyQzx@OWmnH=Xmqi5$kA(#ZpQi;0z"
        "o!KW|EC2BzqbVmzOM!ezpn-fH}3`sAFl@qyCVn*uO<iypDG9mzd;BIw?haCuSEz6pGgP_xnT$iwPFYfGh+w|w_^wizhejqzh?*up"
        "KAySzHbN#zi$W${%;5g|8EEhu7d~(uY(8)E29VrucHVFzxxOYk0uETk3|UypJxdPzh?;v|7Qsazjp}<kAn#bzHbT%zi$c&FYgKoA"
        "8!i@vq20A`)v#fw{8px_ihXczkCb{tAPv&r-"
        "BR#yQ2&V`>PBIudWOU@2(69zq$+wx5Eqxuf+@r_sa|kugwez@68Mezu624zvm1IzwZnQ|L+V5zxxaczwZqR|L+Y6|NjjMw{8vzud"
        "WUWugwk#zwZtSpDqsxpG^-"
        "5pNkI(KmQL2pG6P}pJxyWo`VnxpMwwypQ8{7oxu<Z7sC(<55*7(kHruP59bgGALkGWKj#n$f9DVhpXU$>zvmDM{O1q}{pSz~|K|`"
        "1AMX$eKlcy`zxNOcAMX+gmx2@tkAxHnpRN=MkHr)TpT!gjzr_>@|HTvu_s0|opUo5r-"
        "^~;Wztt28_2v`_bLSKZpXU?_zvmPQ_vaJ||K}75zxNagpRN`OpUoBtpNAI-pKcflzrz>_pUW5t@8=i^o<|u8pGO%98)q2_pJy2f-"
        ")9*Kzy2Hvn<gCzmqr~4kA@uypT`{uzsDU3|HmB(zt<fJKkpz3zwaOkAMYUvzs)2Gzwaaozo#V$pUou+zh@~4zwa#x|L-"
        "jczvnOszac;gw<ACauO&bUpD92Ik0n6~vmrzYw{1iT_iaQ8w{1oVudPN2pDjlTt071Ur$I;ww_`{N_iIQAuWd*P?`=p4zj;UrucJ"
        "r_ud7H2@2f}&uWd>Rud7N4pDRlVzq?Nfn;}pMmqAbo_h(QEpKVYH-)&F{zjaUvkAYALkE2itpQBI-"
        "zoSqI|D#X|@25}+pQ}&_->Xmwzq3#Y_2W<p?d4DjXXj7}o+nWWpC?fX-X~EB-zQNCpKVeJpQ};{pC?lZ^P^M=>!nl)=fzYB_vcgz"
        "zx`AR|NT@6+a*;AmnKyS*Ctg7mqk?x*F{wczqeNj^J7>E=fhYD@8?(vzx!AT|NB@8k0x0Ok40GtpJ!PKzh_wq|7TeVzjs*)kAqnW"
        "zjs>+zwccM|L<K1|NmVH|NmbJzinU%zpG#gz9(S`zb9b{y=7quH)ml9y`y0XFQ;J%AFE*rpQ~XByCr1_w<cu?w?$<Mw}WK~uZ3j^"
        "pNVA&zo%shpQ~jFzprHp|F2~UH}7Q$zprNrw?k<OuSIDIpGj#6zh`L)pKECezi(*?|8HptuY+j`{p)E7FYjpyZ|`Xdzi(>^_seYw"
        "ugz@<@6Bxqzwd1c|L<)HpCy0^kEMVKpRI-on<0n^mqCaL_h*O+pKXW<zjcTSkAa8@kE4hQpQDHgzoUo=|D%Wr@27|fpR0%ozq5!5"
        "pR0-qpC^k6^P`Lj>!pkd=f#W(_vefWzx|8}|NV>!zqgMGpQn%s7w3=(m&KF`kHwe?pXZnfzvq|<|L2$qzxS94zo(!Hz2%?@H|L-"
        "UpQoV-yQQQFx5cChyQ8QHx5KCjuf?bdzvrk4zwf9C|L>>?pC+jZpGBz&pJ%BFpM$9hAMdFNzwfFE`=_l5_s6XXpUtfazpkzczs;@"
        "*zwfRIpT)2VpXaa%mm$Cj=cC98kEPHFx1-"
        "<*uchD#pC#c5pRMHy_h;z|@2BYrpR4H!zisLXzpLsA_vi2lpQrH&zo+sEzwi19|L^(<o&x|1p9262pCbSYpFsc$k3|3qpJM<DpJx"
        "CHzh?jn|7QRSzIOl$zjpu%j)MRSkAnaTkD~wz2g3jgz2g81{o?=%59a_1FXsRXZ|49C@8<vtz4HJHFZTcnANv3bA7=pyUuOXdpJx"
        "FI-"
        ")8{|A9n!?KW738zh?pp9&Z8)A8!H*9qR%L9cKdyp8y03mjVO|j|2n?n;`@W6F~$Dmq7#ypFso)k3|FupG5=;zeNNJ|3w4}_D2K?_"
        "eTT@o=pS_pG^b`-c1Aw-%SJxzEuPYzf}YZpJN0Hb7uq!pJxOLzh?vr_h$qO|7QdWpKSyR-"
        ")#g67j6U!S8fCfzjXu(H+BRHw{`>yzIOx)zjp)*AAAG~pL_%ghk^tOx5ESq_rnAVkHrKEuf+rk@5KZPx6=d)uhj$!pV<TopXUS$z"
        "vl!B@8<*x|K|h>zwZPJ|L+6}zxM<R{{I9D|NjIEpG5@<-$exqpH&44pJxRM-)991pMwPo--87TpOXa&{pSS=AMXVUU+)D9U;hOPz"
        "eNTLo=pY{pG^h|zh?#tooogQpKS&T7j6a$zk>z}o{I(wpNj?xpQ{E6oyi6Y7t00;56uP&AMXYVKko(#fA0ngzwZVL|L+D0KmP^_o"
        "(BgCp9cpDpC<<j7e@yQ4~GW|J@*F+k3k3uk7Ec5pJNCLzhejr|6>RW?`H@KpKAyT-"
        ")jg8zjFu*pKA&V^J5GO>!S<`=feyN@8=8(zxxad|N9IIzjqG`pJxyX-)9gC-Qy4n59bgHPv;N{pJx&Z+oKc;*TWPFkHr)U&&3o9p"
        "XU?`zvmPR-{%wx|K}76zxNah|MwIMzxNgj+hZ6CkHZ)W&%+oBzh@u{z2hJXFXtc%A7>#7pJyQoyQ3rux5Fd~uf-"
        "$^zvm<hzwaap|L-IUpC%;=pG74KpJycspMxa|{pTeLAMYg!U+*OfzwagryJIK{ufr$`pF=4M`)4f*@5e0)pUW)@-"
        "^(ouziuuHzsoKPpTjT;`{y(YpT{){-^VoyzsEKTj{!gm3n4%Xk0C$`k0U?|pCdpDzau~j|06&O?k7MB?<YVCo-05KpDREL-YY-~-"
        "zz{0zB51yzcWAzhe1FJw_`vG_hUc`w{t)WuXR8QpLswEkE1{eucJT;@1sBpud_f3pCdsE-y=Z^pEE%Uzav5lo-"
        "0BMpDRKNooPY}7i&Ta4{bsU535274<|zkhX6zhn;}FByCFmh`yoUM^CLtG>m@`A=O#o7n<+#J+bKi}mnuXG*D6E`k1RwA&n!d=yD"
        ">xxw=zTuuQWsopEyJche1RNmqA1dw?RY-_d!Go=S4&cmq|nl*GWVQw^2k2@nJ*?w_`*K_hUo~_h&>3pKU}6zimVc-"
        ")%$+|7}DHw{t`auXRKUzjZ_kpLs+IzI{XrzkNgs{(VFW|9wOX@BKsy_h&^4-+e_2@25oypQ}X*->XFm-"
        "@8Q$n<+*LmnudIk1R$Cmq|tnpKV48zimbe|7}JJzkNmukBLSKpQ}a+zpF+H|Eop{zq>{Xj|E2xpC?BOzb8iu|0hQZzBfk-zc)t;y"
        ">&+lH+M%0y|YIOFSkbuAG=2ik3mQZuR%x(??Ffk=R-"
        "&ek4Z=h&q+uMuTe+}<zh$*V`E4Pk7Gy*pJPZ0uVY9Gzhg)W=VM3;?_)>`|6@oB?`KE~pKC}8ziUVe-"
        ")l$;|7%DJuX9KWzjH_mzI#Xtzk5gu{(DFY|9eOZ@B2s!?`KI0pKD19-)l(<-"
        "+M_4k4Z`jpKD4AziUbg|7%JLzk5mwj{{2zy>m+nFLz4{AA3s*<3UUc^J7d3w|Yzp_j*hUuY61j?|e)O=fg}2uh~or@7YWW@8?Vkz"
        "xzxI@B2&&|NBe|w^L6FuT@V9pIJ`|zi&?p|8GwUzjsdx|9?*kuai#-"
        "Z~spU*JDr$kE2iu&!bQZw_{)mucKfJpCe%k_h)4a@26!7pQ~jG->YQ`zinm;?`LTWpKECf-)m_KziVm=@8@s|pJ#Cj-"
        ")C_Ozh`m^zwdSm|L=ARo+p3`pC^C{-Y0+x-zR_ypQC^Z-=lyEpR<4po+p9|pC^I}52u0(pLK)^+arhyk0yu;&nAcppE8IFpFxNU-"
        "$959k41<I&qas|pHYYk*<pwZpJRv$-(!dhpJ#{)zh{UF-"
        ")D#l|7VB_pL2)`zITWUzjufV{&$E9|96NAj)RB_kAsK`&Vz^w&x42x3!{h%OQVPikE4hR&!dP6@8^gL-}{IPpJ#~*-)D&m-"
        "*<@$k0y!=k41_KpJ$2+zh{aH|7VH{zjulXkAsQ|z4M9+FZYTHA9sri%Ylpvhk}d>$AXLsyQ7Q>+oOyM`=g8syR(c6`?HJ+ueOW|@"
        "3xEzpSp|+-@1$nkHw4%uf>cC&&7-i@5PJ?uhonS@70V7pV^EG-`R``pXZDUzvqk!-{*`9@8^sP|L2Sfzwe9+|L=?nzxRv^|M!dv-"
        "}{UT{{M^$|No2%yR(i8uhotUzweF;|L=|pzxR#`|No8(pEi#QpOcRYU;mE^ALoz?U+0htpXZPY-{+7DANP<7U-ys--"
        "}jITANP_9pXZbc-{+JH-}jUXpQE4(@8_rrpJ%BG-)E@`zh|lnzwfRJ|L?8}pXaa&-{-IjpCP~s-"
        "yy&Xk0rng&n3VLpE1A+k0rti%OS`Lhe5~+$3e&nuXV@@?{&xupLxg%-"
        "+9OikE6&6ucOEc&!fl+@1w{Hud~Ps@3Y7Xw{yx0ud~VupEJt}@BPdQ-@DHWpQF$U-=ok9pR>>k-?PvPpR>{m@8{SG-}~4KpJ&+$-"
        ")Gqh-*?#x-"
        "*?*zpKSySzhejspKAyUzxxaepJxyY59bgIkHr)VpXU?{zvmPS|K}77zxNaikHZ)XzwaaqAMYg#kE2ivpQ~jHpKECgkE4hSpQoh@p"
        "J%BHzwfRKpXaa(z5@UZzXJdao(ljBp9=sCzasz)o+|(hpDO?izd-"
        ";Dw?hC7pGg1=wPFAaGh+Y@w_^YdzheLlzh?jppKAaNzHa~wzi$8x{%-"
        "&b|8D>cz2g83FXsRZo&y04p9295pCbVbok0N%7efII4@ChCk3|6t4`%@kA7=p!KW709e`f&<pJxFKzh?mq{AU3S{bvCT|7QUVA8!"
        "E+UvB{nKX(BPzjpx)4}$>=kAndW9qR!MUF!i1K5qgHKW_pIzHb5yzi$EzJ!b<9A8!K;zW@Xbw*mwVp9lmDmI?$6mkI<7jtm40j|>"
        "D1yCDP&mnsAdk1PZXvq1z5w?PC9zd-~Hw?hOBzeNNL6G;RNmq`Q+pGgD^2TTMEo=pS{pG^b|zD)!SzfA-"
        "T{!Ii7|4jr8zFh<izg+|jGh+k{w_^khzheXpzh?vtpKAmRpKSyTzik8z|7`>e7j6U$H*N$Bw{8Rs_ih9XzHbB!zi$K#{%-"
        "^f|8E2gzkCD?zI_A?zkLJ@x5ESsuf+rmzvl!DzwZPL|L+70mjVS0j|2q_k3|IxpG5@>zeNQM|3w81_eTW`pG^e}-"
        "%SM!zf}bc^=1VOb7ut%pJxROzh?yu_h$tR|7QgZzjp-;kAnpapMwPqzk>w~|APe#o{I$xpNj<y-irkc--`tdzmo+FpQ{B7->U@-"
        "^}_`W-"
        "N^+E7s~|<SIY$q56uM(Pt64k{pSS?AMXVWKko$$U+)DBfA0khzwZSM|L+A1KmP>`fByvx|NjLHzD))UzfA@Vy=(>yzikE#H*N+Dw"
        "{8XuzHbH$zi$Q%Kko(%zwZVNz6S>kzXt~lzb6L_y+sEMH%A8yA58}gpG^l0A8!W?y@Lk~ABzVJpNj_!J?{q$eeVYhKmP{|zhejtp"
        "KAyVzxxafk0uZdpFt1|k3|p+pJNaVpJxyZzh@8(|7Q>kzIPA|zjqJ}j)M>kkAn~l3!@MWkE0L_59bgJ@8=K<pJx#a-"
        ")9jFzh@E*yLA){w{{c^pL`Syhk_IgyQ35g`=b;LyR#GwueKBnpSlzbx5E?+_rnwnkHr)Wx6>31pV<@)pXU?|zvmPT|K}78zwZ<b|"
        "L+tGzxNaj{{IvV|Nj&WpC%Oy-zF6dpEeZ?pG6f6-$fM+pH&qMpJx>e-"
        ")9vJzwZ_d|L+zIhe8+(yJHv(`(qdkyK@)}pL!S!kHZ)YpF<f8-$NM;pHmqO`)3^t-+mnopUWK#-^(2g-"
        "`gDwzHcB5zi%K6KW8Bfzh@x~A8#QH9qS<sw{9d1zwaarpDrZ~zeObspG_qUzh@;3zk?+Vo{J?6pNl078>=M@pQ|Md7t19K56vYEA"
        "MYg$Kkp?BfA1v>zwads|L-LXKmR2RpUW)_pKdS=zr!#LpUW@|o<}hZpGPqa8)q>LpJy=)563YKzy34~n<h03mqs-VkA^i2pT{)}z"
        "sEHU|Hm~9zt=SkzRxxczt1)dJMT6Ozwb5-k48BRyKX)VpH4pvzau~lo-"
        "05MpDRENw_`vIucJT=pCdsGyCFmjn<+#LmnuXIk1RwCw?RY<mq|nnw_`*MpKU}8zimVe|7}DJzI{XtzkNgu_h&^6@25o!pQ}X--"
        ">XFozimbgzpF+Jzb8iwuR%x*k4Z=juVY9Izhg)YpKC}AziUVg|7%DLzI#Xvzk5gw?`KI2pKD1B-"
        ")l(>ziUbiw|YzruY61luh~otzxzxKzi&?r|8GwWkE2iwpQ~jIpKEChpJ#ClzwdSop8<djjs<`Wj|G4X8zF!Un<0P<pCNz@pCf<_3"
        "nhRIk0pQ%2PS|Fo+p3|pC^C}z9)bTzbAkU{wIJ8|0jS9zBhmjzc+vkpKX8)kAZ*;kE4JLpQC^bzoUQ*|D%8m@27wapR0fj-"
        ">ZNOzq5c0?d5<BXXk(no+p6}pC^F~7iWPC52t|)z9)hVzbAqWy=8(7H)nzjA8mpRpKXE+y`zE*FQ<YGAFF~4pR0llA18whpC^M1n"
        "<0b@yCsASw<d%PpDct7mqCOKw?%{u_h*C*pKXK;-"
        "))2pzjcHRzx{*^mnMY_mqmpPkA;N{pQnWkzo&%^|EGlvzqf@9pKXQ=pR0xpzORN1zpsW2H}8fFpC^Y5AFqcDj{t}ahXRNUk0yu=1"
        "3`!khe3!8k3onGpFxNWzd?u$|3Qchw?l{wk41<KuSJLq??s3VpGk-ezfp(`wo`}<w^N7=u2qN(uT_W)o>_<tpIL|uwPJ`2Gh>Jhk"
        "7I}opJRv&w_}J5zhj6D^J9n%|6_;@pJ#{+zh{UH|7VB{pKFK=-"
        ")o2rzHf*Ozi)^P{%?p3|8Iy4GjoUxw{wULzjKHTuXTtFzITWWzjufX8+nKfpLvK34}6FW{(p!J|9^-"
        "Kj)RB{kAsK|3!{h(kE4hTucL?z@1uweud|2@@8^gN+ark#k0yx>&nAfs*F%X6k41?L&qaw0pJ#~-zh{XI-"
        ")D&o|7VE|zjuiY|96QDkAsN}&x45!w?m2yuSJRspGk@gzh{aJpKFQ?zHf>Qzi)~R{%?v5|8I&6p96~w{b!2|A8(5cUvG;HKX;1^z"
        "juoavq6ju^J9z*w{DCK_il^~zkG}ghk}d@yQ7Q@`=g8uyR(c8ueOW~pSp|;x5JDKkHw4(uf>cE@5PJ^x6_OauhonUpV^EIpXZDWz"
        "vqk$@8^sR|L2Shzwe9;|L=?pzxRv`@BNGn{{M^&|No2(zweC<|L=_q|No5)w{DIMzweF=|L=|rpDvFKzc!BypG}Vpzju!epNo$S-"
        ";0k7zmty)KmU&mfB%mR|NoB+pGA-ipJ$K^-)E2vo`aAKpM#JLpQDfroxzX{7sHSY55<rSkHwG--Q$o959g2!ALoz^Kj)APPv?*ff"
        "9H@4pXZPazvqw){pXMj|L2elAMcP1U+<6%KlhLfzxR*~pJ$Q`AMcV3mx7cGkA##A*Ta+ykHwS>pT(36zr~ac&&8As|HYIH_s5hBp"
        "UspE-_4W^ztxls_2!febLW%{pXZbezvq+;-{+JJ_ve%h|L2qpzxR|3|M!#(pUsvGzxS35pNE$W@8_5dpJ$m2-"
        ")ET&pKYKFzoVcGpR1q@o+qIUpC_RVzx|{PmnNkQkA<ZSpQoh^zo(@P|EHx4zqh3fzx${Rk0z-"
        "Mk432rpJ%BIzh|io|7WQTzjvt&kAtZUzi+AxzwfOK|L?5~|NpHFw{ETsudc2Pug$IuzwfRLkHxSIpXaa)zvr+F|L3p_zxS{VAMdg"
        "ZpKiJgpUb)opGUh4zt_JEk0HPepCP~uzahX3w<Ev|k0rnipDDl$zcIiJwllyCw==*Do;kn_pE<w`k0rqjw<E#~pDDr&vmwL`w{64"
        ">_ie-sw{6A@pDo7>he5~;w`0f*w{yr0uXV@_pLxg(kE6&8ucOEe@1w{Jud~Pu@BPdSn<3B)mqE}B*JIEO_h--ypKZ_#-"
        ")+zgzje?IkAct(kE75GpQF$WzoXC$&!f-`|D(_hpR3Re->c9Jzq8N`pC{1_-"
        "zU)wpKa0%pR3XgpC{7{^P|)Z>!s8T_vh3Mzx~t<|NYbq+a=WumnPK=*Cy2rmqpbK*G1I~zqi*6^JCZy@8{SI*F)J1k44!G&qdh`p"
        "J&+&zh~JD-"
        ")Gqj|7Y0@zjxUT|99C8kAv9^&x6?vzjxaVzwg})|L@%l|Nq?#|Nq|%k0s#@w{7MOpKbCCpR4i=pC|JSzjyl#|Ns9CzApd`zb^m{z"
        "b63=y`upQAFBZkpQ`~4zik8!pQ{B8zHbN(zi$W)zh?;zudWOYugwe%zwZnUzwZqV|L+YAza|h3o-Pm#pDqv$zh@8)zk?7Bo{JC-p"
        "NkL;JEIT{yQ2^dzoQThovIKG8><ivpQ{iJ53Udmuf-"
        "4zKj#n)zvmDQAMX$izwZzY|L+hDo(B;Pp9c{QpC%CvpC=IwpJx#bpMwz%{pS%4AMX(jU+)nOKkpI^zwZ(ayQ35hx5E?-"
        "zvmPUzwZ<c|L+tHpC%OzpG6f7pJx>fzwZ_en<^L$yFnNYmr587k4zX1yJHv)pKcfpzit=}|85u!zJ3@DzkV1Ezrz>}pUW5xp8^>T"
        "j|LeHpF<f9jYJs@k3|^`2SynUo<|uCpGO%DzegDj|3?`OzE>FyzgHOzJ7*aUpJy2jzh@Z@`)3&q|7RHuzjql8kAoQvpUW8y-"
        "^&>dzit{0zegJlzy2Hz`)3^uyMrAKkA@u$pNbs~yOSLapPC&FpT`{yzsDU7|HmB-pUWK$-^(2hzt0^F|IZx_zt<fN{@)!9|KA-AJ"
        "MSG0d+!|$zwaFl|L+|Q|Nk8gzt0~H|IZ%{Jntb5J?|k6Kkp$8zwaRpKkp?Czwadtzwa##zwa;&AMY^@pUXK7zt2AnuWd*Tud7H6z"
        "oSqMpQ}&}o+nWapC?fbzx!AXk0x0Sk40GxpJ!POzh_wu|7TeZzjs*;kAqnazwccQ|L<K5|NmVLzi(*`FYjp$ugz@@zwd1gw_}J6u"
        "cL?!pQDfs_ve%i@8_5epJ$m3-)ET(zo(@Qzh|ipzwfOL|L?60zvr+GpJM<HzheLn|6>3SpKAaPzjFW%4`%@my<-"
        "9nA8P^*pKAgRpFso;zd-"
        "~J|3L%}w?hOD_d^5@k3|FypGgD`zflAZo>>GApIHPBGh+k}pJN0Lw_^kjzheXr^J4@K_hSSO|6>FWpJxOPzh?vv|7QdapKAmTzHb"
        "B$zi$K%{%-^h|8E2izjFi*zIOx;zjp)<pLqlh7kUH^4}1g;{(l4x|9=Dy@8<*#k3|IzpJxRQzh?yw|7Qgbzjp-"
        "=kAnpcw?hUFpGgJ|zh?#xpKAsVzHbH&zi$Q(|8E8kp92RD{bvUbA8!W^KX(TXzjp@?k7Ec9pJNaXpJx>g-"
        ")9vLzhfW{pKBlvk3}U8pJycwzh@;5|7Rr*zjq}Lzi%cEkHatypUXB5pGP+ik0U@1he1RRw_`*O_hUp3uXRKYpLs+Mk7Gy<uVY9K?"
        "_)>~uX9Ka@B2&+pCf<{kE4JNn<0b_mqCOM_h*C-pKXK=-))2rzjcHTpKXQ?pR0xrpC^Y7k3onIk7I}qpJRv)zhj6F|6_;_pKFK?-"
        ")o2tzjKHVpKFQ^^J9z-@8^sTzju!gpJ$K`-)E2x-Q$oB59g2$Pv?*hpJ$Q|*Ta+!kHwS@&&8AupXZbgzvq+=-"
        "{+JL|L2qrzxR|5|M!#*zxS37k0HPg*JIEQkE75I&!f-|zasz-"
        "o+|(kpDO?lw_^YgpCbVeyCDP*mnsAgk1PZaw?PCCmq`Q<w_^kkpKSyWzik8$|7`>hzI_A_zkLJ`_h$tUpQ{BA-"
        ">U@=zikE&zb6L|zhejwpKAyYzxxaipFt20k3|p<pJNaYpJxyczh@8+|7Q>nzIPB0zjqK1j)M>nkAn~okE0L|59bgM@8=K?pJx#dz"
        "h@E;yLA)~w{{c{pL`S#hk_IjyQ35jx5E?<kHr)Zx6>34pV<@-"
        "pXU@0zvmPW|K}7BzwZ<e|L+tJzxNam{{IvY|Nj&ZpC%O#pG6f9pJx>hzwZ_g|L+zLyJHv+pF<fB`)3^wpUWK&-"
        "^(2jzHcB8zi%K9KW8Bizh@y2A8#QKzwaauzeObvpG_qXzh@;6pQ|MgKkp?Ezwadv|L-LapJy=-"
        "zwb5=kE2izpQ~jLpKECkpCNz`k0pQ)he3!BuXTtIpLvK6kE4hWucL?$@1uwhud|2`@BNGqpQDfu@8_5gpJ$m5-"
        ")ET*zoVcJpR1q`o+qIXpC_RYk0z-Pk432upJ%BLzh|ir|7WQWzjvt*zi+A!zwfON|L?62|NpHIzwfROkHxSLpXaa-"
        "zvr+I|L3p|zxS{YAMdgck0s#`pR4i@pC|JVzjyl&|Ns9F"
    ),
}
COUNTS = {3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}


def masks(n):
    raw = base64.b85decode(DATA[n])
    return list(struct.unpack("<%dI" % (len(raw) // 4), raw))


def check_canonical(n, edges, eidx, mask, deg):
    blocks = []
    i = 0
    while i < n:
        j = i
        while j < n and deg[j] == deg[i]:
            j += 1
        blocks.append(list(range(i, j)))
        i = j
    for combo in itertools.product(*[itertools.permutations(b) for b in blocks]):
        p = [0] * n
        for b, perm in zip(blocks, combo):
            for old, new in zip(b, perm):
                p[old] = new
        nm = 0
        mm = mask
        e = 0
        while mm:
            if mm & 1:
                i, j = edges[e]
                u, v = p[i], p[j]
                if u > v:
                    u, v = v, u
                nm |= 1 << eidx[(u, v)]
            mm >>= 1
            e += 1
        assert nm <= mask, ("not canonical", n, mask)


def derivative(n, adj, deg):
    """Exact Phi_G'(1) as a Fraction (G non-regular)."""
    L = 1
    for x in set(deg):
        L = L * x // math.gcd(L, x)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx = {p: k for k, p in enumerate(pairs)}
    m = len(pairs)
    A = [[0] * (m + 1) for _ in range(m)]
    for (x, y) in pairs:
        r = idx[(x, y)]
        A[r][m] = n * L
        for (a, b) in [(x, y), (y, x)]:
            for z in adj[a]:
                c = L // deg[z]
                A[r][r] += c
                if z != b:
                    A[r][idx[(z, b) if z < b else (b, z)]] -= c
    prev = 1
    for k in range(m - 1):
        if A[k][k] == 0:
            piv = next(r for r in range(k + 1, m) if A[r][k] != 0)
            A[k], A[piv] = A[piv], A[k]
        Akk = A[k][k]
        Ak = A[k]
        for i in range(k + 1, m):
            Ai = A[i]
            Aik = Ai[k]
            if Aik == 0:
                if Akk != prev:
                    for j in range(k + 1, m + 1):
                        Ai[j] = Ai[j] * Akk // prev
                continue
            for j in range(k + 1, m + 1):
                Ai[j] = (Ai[j] * Akk - Aik * Ak[j]) // prev
            Ai[k] = 0
        prev = Akk
    tau = [Fraction(0)] * m
    for i in range(m - 1, -1, -1):
        s = Fraction(A[i][m])
        Ai = A[i]
        for j in range(i + 1, m):
            if Ai[j]:
                s -= Ai[j] * tau[j]
        tau[i] = s / Ai[i]
    S = sum(
        tau[idx[(i, j)]] / Fraction(deg[i] * deg[j])
        for i in range(n)
        for j in adj[i]
        if i < j
    )
    Z = sum(Fraction(1, x) for x in deg)
    return 2 * S / (n * n * Z)


total = 0
regular = 0
below = 0
above = 0
for n in range(3, 9):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    eidx = {e: k for k, e in enumerate(edges)}
    ms = masks(n)
    assert len(ms) == COUNTS[n], (n, len(ms))
    assert len(set(ms)) == len(ms), n
    target = Fraction(n - 1, 2 * n)
    for mask in ms:
        adj = [[] for _ in range(n)]
        for e, (i, j) in enumerate(edges):
            if mask >> e & 1:
                adj[i].append(j)
                adj[j].append(i)
        deg = [len(a) for a in adj]
        assert all(deg[i] >= deg[i + 1] for i in range(n - 1)), (n, mask)
        assert min(deg) >= 1, (n, mask)
        vis = {0}
        stack = [0]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    stack.append(y)
        assert len(vis) == n, ("disconnected", n, mask)
        check_canonical(n, edges, eidx, mask, deg)
        total += 1
        if len(set(deg)) == 1:
            regular += 1
            continue
        dv = derivative(n, adj, deg)
        assert dv != target, ("tangent non-regular graph", n, mask)
        if dv < target:
            below += 1
        else:
            above += 1
    print("N=%d: %d graphs verified" % (n, len(ms)))
print(
    "total %d connected graphs N=3..8; %d regular (Phi=Phi0), "
    "%d derivative below, %d above (N-1)/(2N); none is a Bd reducer"
    % (total, regular, below, above)
)
print(json.dumps({"interval": ["8", "8"]}))
