func main() => integer
begin
    let last = 1;
    var total: integer = 0;
    for i = 0 to last do
        total = total + i;
    end;
    return total;
end;
