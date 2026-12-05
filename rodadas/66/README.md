# Rodada 66 · Bifurcação com apenas três folhas

A cota $2n-2$ vale também quando as únicas folhas disponíveis do lado da bifurcação são as três originais. Para cada um dos 121 pivôs da rodada 62, qualquer escolha do centro e qualquer uma das duas orientações internas, `ForkBoundary.boundary` cobre $r=0$ e todo $t\ge0$. Junto com a rodada 65, `ForkBoundary.all_counts` quantifica sobre todos os naturais $r,t$, com $n=16+r+t$. [Enunciados rotulados](Sumner_ForkBoundary.lean) · [Quatro folhas](../65/README.md) · [Conjectura-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

## A dificuldade com o vértice livre

Em um triângulo dirigido, cada imagem tem um sucessor e um predecessor. Se alguma delas tem ainda uma seta no sentido correto com um vértice livre, obtemos a segunda ponta. Há um torneio explícito de cinco vértices, para cada sinal, em que as três folhas se imergem no pivô marcado e o vértice livre não permite realizar a bifurcação mantendo esse pivô. A prova global permite escolher outro pivô. [Critério de reparo e exemplo exato](Sumner_ForkSpare.lean)

## Prova para valores arbitrários de t

Inverta todas as setas, se necessário, para que o pivô $p$ aponte para a raiz do ramo de doze vértices. Seja $B$ uma cota certificada para esse ramo e $M=30+2t$. As cotas usadas estão entre 16 e 22. O argumento estrutural vale quando $B\le15+2t$, em particular para todo $t\ge4$. [Lema estrutural](Sumner_ForkRange.lean) · [Cotas por pivô](../62/sites.csv)

* Se pelo menos seis vértices têm grau de entrada menor que quatro, esses seis admitem a pequena estrela orientada formada pelo centro, pelas duas pontas e por $p$. O grande grau de saída de $p$ deixa lugar para o ramo e as $t$ folhas, mesmo após excluir as três posições já ocupadas.
* Nos demais casos há pelo menos $25+2t$ vértices com quatro predecessores ou mais. Se $12+t\ge B$, escolhemos entre eles um pivô com pelo menos $12+t$ sucessores. Se $12+t<B$, usamos nesse conjunto o certificado da árvore podada da rodada 62. Quando o pivô encontrado tem pelo menos $B$ sucessores, podemos reconstruir o ramo entre eles. Caso contrário, o grau de entrada é pelo menos 15. Apenas onze vértices antigos do ramo podem consumir posições de entrada. As quatro posições disponíveis comportam a bifurcação de qualquer sinal.

Os casos com $B>15+2t$ dão 746 combinações de pivô, sinal normalizado e contagem de folhas. São 242 em $t=0$, 226 em $t=1$, 200 em $t=2$ e 78 em $t=3$. Até isomorfismo e reversão, 632 árvores distintas bastam. As provas finitas usam caminhos, certificados de graus e de arestas, ou redução por poda. Cada uma fornece uma imersão em **qualquer** torneio da ordem indicada. A tabela inclui a transformação de coordenadas para cada prova. [Tabela completa](finite_windows.csv) · [Transporte para todos os rótulos originais](Sumner_ForkLabels.lean)

**Reprodução.** Execute `python3 make_fork_windows.py`, `python3 make_fork_catalogue.py` e `python3 check_windows.py` nesta pasta. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../66 --cached`. Consultamos os certificados nas rodadas 41–64, os lemas da Mathlib sobre imersões de conjuntos finitos, o trabalho de Dross e Havet e a verificação de Mat até ordem 16. O ganho desta rodada é a cota uniforme para as famílias com bifurcação. A cota mais forte na fronteira $r=0$ permanece uma questão separada. [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Mat](https://aixiv.online/abs/2611.03526)

## Validação e registro

Compilamos os 69 módulos de prova com Lean 4.8.0 e auditamos 9 declarações com `#print axioms`. As dependências se limitam a `propext`, `Classical.choice` e `Quot.sound`. A segunda verificação pelo núcleo revalidou 41 declarações nos módulos indicados. [Relatório de verificação](verification.log)

A [nota 1367073 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1367072) registra o avanço parcial. A conjectura geral continua em aberto.
