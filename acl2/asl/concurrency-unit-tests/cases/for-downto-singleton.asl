func main() => integer
begin
    let first = -1;
    let last = -1;
    var total: integer = 5;
    for i = first downto last do
        total = (total * 10) + i;
    end;
    return total;
end;
