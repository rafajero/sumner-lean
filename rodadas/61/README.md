# Rodada 61 · Acrescentar folhas nos dois sentidos no mesmo pivô

**Alvo do projeto.** A conjectura de Sumner pede que todo torneio com pelo menos $2n-2$ vértices contenha uma cópia de cada árvore orientada de ordem $n\ge2$. Para as seis bases de ordem 16 em que usamos um pivô misto na rodada 60, provamos algo mais forte. Fixado o pivô de cada ficha, podemos acrescentar $t$ folhas na direção dos ramos antigos e $r$ na direção oposta, independentemente, inclusive zero. A árvore de ordem $n=16+r+t$ se imerge em todo torneio com pelo menos $2n-3$ vértices. Por exemplo, com uma folha nova em cada sentido, todo torneio de ordem 33 contém a árvore de ordem 18. A rodada anterior tratava uma direção por vez. [Teorema das seis bases](Sumner_PendantCases.lean) · [Rodada 60](../60/README.md) · [Alvo no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

## O critério para qualquer ordem

Oriente a descrição de modo que os ramos antigos saiam do pivô $p$. Do outro lado, suponha que todos os $a\ge1$ vizinhos sejam folhas apontando para $p$. Seja $F$ a floresta no lado dos ramos, com $f\ge1$ vértices. O pivô aponta para $d$ raízes de componentes de $F$. Seja $B$ uma ordem em que todo torneio já contém $F$. Chame de $H_t$ a árvore obtida mantendo $p$, $F$ e $t$ novas folhas saindo de $p$, e retirando as folhas que apontavam para ele. A inversão global das setas dá o outro sentido. [Modelo e lema de imersão](Sumner_PendantPivot.lean) · [Transporte para os rótulos originais](Sumner_PendantLabels.lean)

Para obter a ordem $2n-3+e$ com $n=f+1+a+r+t$, o lema dá duas possibilidades.

- Se $f+t\ge B$, basta a regra dos graus aplicada ao pivô, com $e=0$.
- Se $f+t<B$, basta que $H_t$ se imerja em todo torneio de ordem $2(f+t)+e$ e que $B+1\le f+a+d+r+2t+e$.

A segunda possibilidade usa a seguinte contagem. No máximo $2(a+r)-1$ vértices do torneio têm menos de $a+r$ predecessores. Nos demais vértices cabe $H_t$. Se o pivô encontrado tem pelo menos $B$ sucessores, colocamos a floresta e as novas folhas diretamente. Caso contrário, contamos as vagas entre os predecessores do pivô. As $d$ raízes e as $t$ novas folhas já estão entre os sucessores. Assim, no máximo $f-d$ dos antigos vértices podem ocupar as vagas de entrada. A desigualdade garante espaço para restaurar todas as $a+r$ folhas. [Lemas few_predecessors e at_counts](Sumner_PendantPivot.lean)

Isso fornece uma redução indutiva. Para uma base de ordem $m=f+a+1$, se $B\le m-1$ e $d\ge1$, basta provar a cota ordinária de Sumner para as árvores podadas de ordem **estritamente menor** que $m$. Se $B\le m$ e $d\ge2$, bastam ordens até $m$. Em ambos os casos obtemos $2n-3$ para todos os pares $(r,t)$. Quatro das seis bases entram no primeiro caso. As outras duas usam o segundo. As sete instâncias curtas necessárias às seis bases têm certificados explícitos. [Corolários from_smaller e through_base](Sumner_PendantPivot.lean) · [Custos por ficha e por pivô](cases.csv)

## Teste fora das 72 árvores de partida

Examinamos todas as outras 420 fichas do tipo `adaptive-packing` no suplemento de Mat, com os rótulos e as orientações originais. Em 302 árvores encontramos 529 escolhas em que há apenas folhas de um lado do pivô e pelo menos um ramo de tamanho dois ou mais no outro. Retivemos todas as escolhas com um dos quatro perfis das seis bases. Os perfis, no formato “folhas opostas / tamanhos dos ramos”, são $1/(1,1,1,11)$, $2/(1,1,11)$, $1/(7,7)$ e $2/(5,8)$. Eles aparecem 21, 27, 6 e 3 vezes. A seleção antecede o cálculo dos certificados. [Fichas externas](adaptive_outside.csv) · [Seleção reproduzível](sites.py) · [Suplemento de Mat](https://zenodo.org/records/24663659)

| Garantia para todo $r,t\ge0$ | Escolhas de pivô externas | Árvores externas distintas |
|---|---:|---:|
| $2n-2$ | 57 de 57 | 38 de 38 |
| $2n-3$ | 55 de 57 | 36 de 38 |

A regra de graus e as cotas das árvores podadas, sozinhas, deram $2n-3$ em 41 pivôs e $2n-2$ em 46 desde a origem. Procuramos então certificados individuais nos 35 pares de quantidades de folhas que ficavam abaixo da margem para $2n-3$. Com esses certificados, as 57 escolhas dão a cota ordinária no quadrante inteiro. Em 55 delas vale a cota mais forte no quadrante inteiro. Cada afirmação vale em **todos** os torneios do tamanho indicado e para as infinitas quantidades de folhas declaradas. Estes números se referem ao recorte dos quatro perfis. [Teoremas finais](Sumner_PendantFamilies.lean) · [Uma linha por família](family_bounds.csv) · [35 pares de contagens](corner_bounds.csv)

Nas outras duas escolhas, a cota mais forte vale salvo em cinco pares. Em `c16-029982737` faltam $(r,t)=(0,0),(1,0),(2,0)$. Em `c16-226798825` faltam $(0,0),(1,0)$. As cinco instâncias satisfazem $2n-2$. O pivô é 0 e a direção dos ramos é de saída nas duas fichas. Nenhuma instância ficou pendente para a cota original. [Teorema sharp_except_five](Sumner_PendantSharp.lean) · [Conferência independente das contagens e dos rótulos](check_results.py)

**Como as duas lacunas intermediárias foram fechadas.** Para `c16-226798820` e `c16-226798831` com $t=2$, restringir a busca a componentes de até 12 vértices fornecia um certificado para a árvore podada de ordem 17 em torneios de ordem 34. Examinamos os demais pivôs e obtivemos certificados na ordem 32. A busca também recuperou a cota ordinária de todas as 213 árvores podadas rotuladas distintas usadas nesta rodada. [Regra e busca dos certificados](make_pendant.py) · [Custos de cada árvore podada](cases.csv)

**Alcance.** O lema estrutural vale em qualquer ordem sob as hipóteses sobre a floresta e as árvores podadas. O teste externo cobre quatro perfis de ramos da coleção de Mat. O próximo teste é aplicar o critério aos outros 472 pivôs com folhas de um lado, incluindo 264 árvores externas sem nenhum pivô entre os 57 testados. Para o enunciado geral, permanece a questão dos pivôs com ramos de mais de um vértice nos dois sentidos.

**Reutilização e referências.** Usamos a regra dos graus, o empacotamento disjunto de florestas, o critério dos caminhos voltados para a raiz e os certificados de pivôs e de pares de pivôs já verificados no projeto. Consultamos o critério de Mat e seu suplemento de ordem 16, as cotas gerais de Dross e Havet e os lemas de graus, cardinalidades e conjuntos finitos disponíveis na Mathlib 4.8. O transporte para os rótulos da ficha e a contagem das novas folhas nos dois sentidos estão explícitos nesta rodada. [Caminhos, rodada 30](../30/Sumner_InputTree.lean) · [Florestas, rodada 34](../34/Sumner_ForestBudget.lean) · [Pivôs, rodada 35](../35/Sumner_Pivot.lean) · [Mat](https://zenodo.org/records/24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167)

**Reprodução.** Nesta pasta, execute `python3 sites.py`, `python3 make_pendant.py --check`, `python3 make_corners.py --check` e `python3 check_results.py`. Para conferir as 420 fichas contra o suplemento original, use `python3 sites.py --ledger CAMINHO_PARA/proofs.jsonl`. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../61` com o toolchain do projeto. A opção `--cached` reaproveita módulos anteriores importáveis. [Auditoria](Sumner_Audit61.lean) · [Verificação](verification.log)

**Validação em Lean 4.8.0.** Compilamos os módulos afetados com avisos tratados como erro. A auditoria de 18 declarações encontrou unicamente os axiomas padrão `propext`, `Quot.sound` e `Classical.choice`. O núcleo revalidou 13.507 declarações acima do módulo verificado na rodada 60. Os arquivos gerados e as contagens foram reproduzidos.

Registro no Left to Solve como [nota pública 1315974](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1315973). A submissão oficial do enunciado completo continua em aberto.
