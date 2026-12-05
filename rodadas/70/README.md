# Rodada 70 · Dois lados de uma bifurcação e caminhos de quatro vértices

A conjectura de Sumner pede que toda árvore orientada de ordem $n\ge2$ se imerja em todo torneio de ordem $2n-2$. Nesta rodada trabalhamos com os 121 pivôs em 95 árvores de base de ordem 16 do catálogo. Cada pivô separa um ramo de 12 vértices e três folhas do outro lado. Escrevemos $r$ para o número de folhas acrescentadas do lado das três antigas e $t$ para o número de folhas acrescentadas do lado do ramo maior. Os rótulos e as duas direções originais do pivô são preservados. [Alvo oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Árvores e pivôs](../62/sites.csv)

## 1. A bifurcação com crescimento dos dois lados

Escolha uma das três folhas antigas como centro e mantenha sua ligação com o pivô. Transfira as outras duas folhas do pivô para esse centro, com ambas as setas entrando nele ou ambas saindo dele. A árvore tem $n=16+r+t$ vértices. **Todo torneio de ordem pelo menos $2n-6$ contém essa árvore, para qualquer $r\ge0$, assim que $t$ atinge o limiar do pivô.** Os 121 limiares da rodada 69 continuam válidos e vão de 4 a 10. A rodada 69 dava essa ordem para $r=0$. [Teoremas para os 121 pivôs](Sumner_BilateralCatalogue.lean) · [Limiar por pivô](../69/sites.csv)

Após uma eventual inversão global das setas, ponha $a=3+r$ e $b=12+t$. Um pivô com $a$ predecessores e $b$ sucessores permite colocar os dois lados separadamente quando $r>0$. Se tal pivô faltar, o conjunto $L$ dos vértices com menos de $a$ predecessores tem entre $2a-3$ e $2a-1$ elementos. Na igualdade superior, $L$ é regular e todas as suas setas para o complemento apontam para fora. Escolhemos o pivô em $L$ e colocamos ali a bifurcação com uma ponta entre seus sucessores. Restam $r$ predecessores para as folhas. Nos outros dois tamanhos, encontramos um pivô com $b-1$ sucessores e um predecessor com pelo menos $b-2$ sucessores comuns com ele. Esse predecessor recebe uma fonte do ramo maior diferente da raiz. Os certificados do ramo e do ramo sem a fonte completam a imersão. [Caso regular](Sumner_RegularFork.lean) · [Critério para dois ramos](Sumner_BilateralFork.lean) · [Transporte de rótulos](Sumner_BilateralLabels.lean)

## 2. A cota $2n-4$ para poucas folhas

Fixamos $r=0$. Cada linha abaixo tem 242 combinações, uma para cada pivô e sentido das duas setas internas. Cada certificado cobre qualquer escolha do centro e **todos** os torneios da ordem indicada ou maior.

| $t$ | Ordem da árvore | Ordem do torneio | Combinações certificadas | Pivôs com ambos os sentidos |
|---:|---:|---:|---:|---:|
| 0 | 16 | 28 | 106 de 242 | 41 |
| 1 | 17 | 30 | 171 de 242 | 62 |
| 2 | 18 | 32 | 181 de 242 | 80 |

São 458 de 726 combinações, em 113 dos 121 pivôs. Em 41 deles, os dois sentidos estão cobertos nos três valores de $t$. Os dois pilotos da rodada 69 já registravam 12 dessas combinações. A ampliação é de 446 em relação a esse registro. O catálogo de Lean verifica a contagem e a distinção das entradas. As 268 entradas em aberto identificam onde a busca por certificados de graus e sequências de inserção parou. [Catálogo formal](Sumner_ShortCatalogue.lean) · [Tabela para zero folhas](windows0.csv) · [Uma folha](windows1.csv) · [Duas folhas](windows2.csv)

No **pivô 12 de `c16-028354051`**, bastava fechar $t=3$ para ligar a tabela ao teorema da rodada 69, que nesse pivô começa em $t=4$. As duas orientações admitem certificados na ordem 34. Obtemos **$2n-4$ para todo $t\ge0$** e qualquer centro nesse terceiro pivô. [Teorema para todo $t$](Sumner_ShortBridge.lean)

## 4. Um caminho de quatro vértices

Usamos as três folhas originais e uma nova folha do mesmo lado para formar um caminho. Substituímos suas quatro arestas com o pivô pelas três arestas do caminho e uma única ligação ao pivô, em qualquer um dos quatro vértices. As outras $r$ folhas desse lado e as $t$ do lado do ramo maior continuam no pivô. Agora $n=17+r+t$. **Todas as oito orientações do caminho, incluindo as duas alternadas, satisfazem $2n-2$ nos 121 pivôs para todo $r,t\ge0$. Em 70 pivôs vale também $2n-3$ para todo $r,t$.** A prova preserva ainda a cota individual da rodada 62 em cada par de contagens. [Enunciados rotulados e contagem dos 70 pivôs](Sumner_PathCatalogue.lean) · [Imersão anterior com folhas](../62/Sumner_SingleBranchCases.lean)

Cada um dos 64 torneios rotulados de quatro vértices contém cada uma das oito orientações. O Lean verifica uma permutação testemunha em cada combinação. Dada uma imersão da árvore com folhas, permutamos somente as quatro imagens reservadas. Todas elas têm a relação correta com o pivô, por isso a escolha do vértice de ligação é livre. O fato hamiltoniano de ordem quatro é um caso conhecido do teorema de Havet e Thomassé. Aqui ele permite transformar as fichas com folhas em fichas com caminho, ao mesmo custo. [Tabela finita e lema de substituição](Sumner_FourVertexPath.lean) · [Aplicação ao crescimento](Sumner_PathGrowth.lean) · [Havet e Thomassé](https://www.sciencedirect.com/science/article/pii/S0095895699919457)

Acima do limiar individual $t$, o caminho também satisfaz **$2n-6$** para qualquer $r$, qualquer orientação e qualquer vértice de ligação. O único caso novo do critério de dois ramos é um torneio regular de grau $r+3$ no lado do caminho. Se $r>0$, escolhemos um triângulo que dá a seta da raiz para o pivô e coloca um vizinho do caminho entre os sucessores do pivô. Os dois vértices restantes do caminho entram sucessivamente pelo grau mínimo. Sobram pelo menos $r$ predecessores para as folhas. Se $r=0$, tomamos um triângulo cíclico e um quarto vértice atingido por um de seus vértices. Cada um dos quatro tem um predecessor entre os quatro. A imagem da raiz tem, portanto, um sucessor externo para servir de pivô. [Lema do caminho no bloco regular](Sumner_RegularPath.lean) · [Transporte para as árvores rotuladas](Sumner_PathSavingsLabels.lean) · [Teorema dos 121 limiares](Sumner_PathSavingsCatalogue.lean) · [Nota estrutural 1435841 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1435840)

## Validação e alcance

Consultamos as rodadas 61, 62, 65, 66, 68 e 69, as permutações e imersões da Mathlib 4.8, a verificação de Mat para a ordem 16 e as cotas gerais de Dross–Havet e Ai–Lian. O alvo para árvores orientadas arbitrárias segue em aberto. O próximo alvo estrutural é substituir quatro por seis vértices no caminho, conservando a raiz escolhida e a cota $2n-6$. Na tabela de poucos acréscimos, uma meta menor é o pivô 12 de `c16-028354067`, onde restam $t=3,4$ nas duas orientações para obter $2n-4$ para todo $t$. [Mat](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Ai e Lian](https://doi.org/10.48550/arXiv.2608.11667)

Os 35 módulos de prova compilaram no Lean 4.8.0 com avisos tratados como erros. A auditoria de 27 enunciados encontrou apenas os axiomas padrão `propext`, `Classical.choice` e `Quot.sound`. Uma segunda verificação pelo núcleo revalidou 132 declarações estruturais.

Para reproduzir, execute `python3 rodadas/70/make_windows.py T` para cada $T=0,1,2$. O programa compara os certificados e tabelas com os arquivos publicados. A opção `--search` recalcula também as decisões da busca. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../70 --cached` com Lean 4.8.0. [Auditoria de axiomas](Sumner_Audit70.lean) · [Revalidação pelo núcleo](Sumner_Replay70.lean) · [Relatório de verificação](verification.log)
